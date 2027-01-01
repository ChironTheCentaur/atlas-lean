/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CountRow

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: several counts on one pair row

`markedData_count` adds one count (L) of Lemma C.4 (b) to a certificate. The pole files of the pair
`(26, 24)` with `R > 2.420` (`CertAF`) carry up to sixteen counts with the same pole, each of
Lemma C.4 (b) or Lemma C.5 (b), with constant coefficients `c_l ≥ 0`. Here a list `ks` of counts
(`CountSpec`: `J̄`, `J`, `c₀`), each a term `IsTermF` of the certificate, is added at once: the
constant becomes `C + Σ_l c_l J̄_l` and the pair rows of type `(s, p)` lose `N Σ_l c_l J_l(x, a)`
(`cSum`).

* `CountSpec`, `cSum`: a count's data and the sum `Σ_l c_l J_l`.
* `markedData_counts`: `MarkedData` for `Υ + Σ_l count_l`, `C + Σ_l c_l J̄_l` and the rows of type
  `(s, p)` less `N cSum`, from the three parts of a certificate, the counts' terms, the bounds of
  the new rows and `C + Σ_l c_l J̄_l + Σ L < 0`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit Charts
open scoped Classical

variable {C ι : Type} [Fintype ι]

/-- The data of a count with a constant coefficient: `J̄`, `J` and the coefficient `c₀`. -/
structure CountSpec where
  /-- The bound `J̄` of the count. -/
  Jbar : ℝ
  /-- The function `J(x, u)`. -/
  J : ℝ → ℝ → ℝ
  /-- The constant coefficient `c₀`. -/
  c0 : ℝ

/-- `Σ_l c_l J_l(x, u)`. -/
noncomputable def cSum (ks : List CountSpec) (x u : ℝ) : ℝ := (ks.map fun κ => κ.c0 * κ.J x u).sum

/-- The counts' terms of the certificate, `Σ_l c_l (J̄_l − Σ_i J_l(x_{i*}, u_i))`. -/
noncomputable def countsTerm (S : System C ι) (pole : ι) (s : C) (ks : List CountSpec)
    (x : ι → E4) (u : ι → ℝ) : ℝ :=
  (ks.map fun κ => S.Count pole s κ.Jbar κ.J (fun _ => κ.c0) x u).sum

theorem countsTerm_eq (S : System C ι) (pole : ι) (s : C) (ks : List CountSpec)
    (x : ι → E4) (u : ι → ℝ) :
    countsTerm S pole s ks x u = (ks.map fun κ => κ.c0 * κ.Jbar).sum -
      ∑ i ∈ univ.filter (fun i => S.cls i = s), cSum ks (inner ℝ (x i) (x pole)) (u i) := by
  unfold countsTerm cSum
  induction ks with
  | nil => simp
  | cons κ ks ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [System.Count, sum_add_distrib, ← mul_sum]
    ring

/-- **Several counts on a pair row.** A certificate meeting `IsCertificateF`, `RowIdentity` and
`DomainsContain`, plus counts `ks` (each a term `IsTermF` with constant coefficient) with one pole
alone in its class `p ≠ s`, gives `MarkedData` for `Υ + Σ_l count_l`, constant `C + Σ_l c_l J̄_l`
and the rows of type `(s, p)` (exactly one in `P`) less `N Σ_l c_l J_l`, once these rows are
bounded and `C + Σ_l c_l J̄_l + Σ L < 0`. -/
theorem markedData_counts [Fintype C] (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ)
    (P : List (PairRow C)) (T : List (TripleRow C))
    (hC : IsCertificateF S Υ) (hI : RowIdentity S Υ c P T) (hD : DomainsContain S P T)
    (pole : ι) (s : C) (hne : S.cls pole ≠ s) (ks : List CountSpec)
    (hks : ∀ κ ∈ ks, IsTermF S (S.Count pole s κ.Jbar κ.J (fun _ => κ.c0)))
    (huniq : ∀ j, S.cls j = S.cls pole → j = pole)
    (hone : (P.map fun ρ => if ρ.r = s ∧ ρ.s = S.cls pole then (1 : ℝ) else 0).sum = 1)
    (hR : RowsBounded
      (addCount P s (S.cls pole) ((S.pairTuples s (S.cls pole)).card : ℝ) (cSum ks)) T)
    (hN : c + (ks.map fun κ => κ.c0 * κ.Jbar).sum + (P.map fun ρ => ρ.L).sum +
      (T.map fun ρ => ρ.L).sum < 0) :
    MarkedData S (fun x u => Υ x u + countsTerm S pole s ks x u)
      (c + (ks.map fun κ => κ.c0 * κ.Jbar).sum)
      (addCount P s (S.cls pole) ((S.pairTuples s (S.cls pole)).card : ℝ) (cSum ks)) T := by
  set p := S.cls pole
  set k : ℝ := ((S.pairTuples s p).card : ℝ)
  have hL : ((addCount P s p k (cSum ks)).map fun ρ => ρ.L) = P.map fun ρ => ρ.L := by
    unfold addCount
    rw [List.map_map]
    refine List.map_congr_left fun ρ _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hrs : ∀ ρ' ∈ addCount P s p k (cSum ks),
      ∃ ρ ∈ P, ρ'.r = ρ.r ∧ ρ'.s = ρ.s ∧ ρ'.D = ρ.D := by
    intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    refine ⟨ρ, hρ, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ⟨?_, hI.2.1, ?_⟩, ⟨?_, hD.2⟩, hR, ?_⟩
  · obtain ⟨ts, hts, hΥ⟩ := hC
    refine ⟨ts ++ ks.map fun κ => S.Count pole s κ.Jbar κ.J (fun _ => κ.c0), ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact hts t ht
      · obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 ht
        exact hks κ hκ
    · intro x u
      rw [List.map_append, List.sum_append, ← hΥ, List.map_map]
      rfl
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, _⟩ := hrs ρ' hρ'
    rw [hr, hs]; exact hI.1 ρ hρ
  · intro x u hx hu
    have hJ :
        ∑ p' ∈ S.pairTuples s p, cSum ks (inner ℝ (x p'.1) (x p'.2)) (u p'.1) =
        ∑ i ∈ univ.filter (fun i => S.cls i = s), cSum ks (inner ℝ (x i) (x pole)) (u i) :=
      sum_pairTuples_pole S pole s hne huniq fun i j => cSum ks (inner ℝ (x i) (x j)) (u i)
    set sJ := ∑ i ∈ univ.filter (fun i => S.cls i = s), cSum ks (inner ℝ (x i) (x pole)) (u i)
    have hmap : ((addCount P s p k (cSum ks)).map fun ρ => S.pairMean ρ x u) =
        P.map fun ρ => S.pairMean ρ x u -
          (if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0) * sJ := by
      unfold addCount
      rw [List.map_map]
      refine List.map_congr_left fun ρ _ => ?_
      simp only [Function.comp_apply]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        have e := pairMean_countRow S ρ 1 (cSum ks) x u
        rw [h1, h2, hJ] at e
        simp only [one_mul] at e
        rw [e]; ring
      · ring
    change Υ x u + _ = _
    rw [hI.2.2 x u hx hu, hmap, lsum_sub_mul, hone, countsTerm_eq]
    ring
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, hd⟩ := hrs ρ' hρ'
    rw [hr, hs, hd]; exact hD.1 ρ hρ
  · unfold BoundNegative
    rw [hL]; linarith

end D4Packing.MarkedBridge
