/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.RootBData
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Bounds

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge for certificates with forms of Lemma 4.4 (b)

`FormDataB` is a certificate of the base form (`FormData`) together with forms of Lemma 4.4 (b)
(`RootBData`), as in the deposit's `pair_28_20_n22_m5.py`. Its `Υ` is the sum of the two, and its
one-point, pair and triple parts `G1`, `G2`, `G3` the sums of theirs; the rows are built from them
as for `FormData` (`pairRowsB`, `tripleRowsB`). This file proves for them what `Data.lean` to
`Bounds.lean` prove for `FormData`: `Υ` over points (`ups_eq`), the certificate (`isCertificateF`),
the identity (4.3) (`rowIdentity_ofB`), the domains, the row bounds from charts
(`rowsBounded_ofB`), and `MarkedData` (`markedData_ofB`). The only new point is that the triple
part `G3` is affine in the marks of all three points, not only the root's (`G3_affT`,
`mainT_affT'`).
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit Charts
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## Affine triple parts -/

namespace AffT

/-- A function of the cosines times one of the marks is affine. -/
theorem lin (q : Fin 3) (K : ℝ → ℝ → ℝ → ℝ) :
    AffT (fun X Y Z a b d => K X Y Z * ![a, b, d] q) := by
  fin_cases q
  · exact ⟨fun _ _ _ => 0, K, fun _ _ _ => 0, fun _ _ _ => 0, fun X Y Z a b d => by simp⟩
  · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, K, fun _ _ _ => 0, fun X Y Z a b d => by simp⟩
  · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, K, fun X Y Z a b d => by simp⟩

end AffT

omit [Fintype C] in
/-- A term of the main triple rows is affine in the marks when `G3` is, in all three marks. -/
theorem termσ_affT' (G3 : Fn3 C) (hG : ∀ r s t, AffT (G3 r s t)) (r s t : C)
    (σ : Fin 3 × Fin 3 × Fin 3) :
    AffT (fun X Y Z A B D => termσ G3 r s t X Y Z A B D σ) := by
  obtain ⟨K, K0, K1, K2, h⟩ := hG (![r, s, t] σ.1) (![r, s, t] σ.2.1) (![r, s, t] σ.2.2)
  let tr : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ := fun G X Y Z =>
    G (sd3 X Y Z σ.1 σ.2.1) (sd3 X Y Z σ.1 σ.2.2) (sd3 X Y Z σ.2.1 σ.2.2)
  have hsum := AffT.add (AffT.add (AffT.add
    (⟨tr K, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun X Y Z a b d => by ring⟩ :
      AffT fun X Y Z a b d => tr K X Y Z)
    (AffT.lin σ.1 (tr K0))) (AffT.lin σ.2.1 (tr K1))) (AffT.lin σ.2.2 (tr K2))
  obtain ⟨A', B0, B1, B2, h'⟩ := hsum
  refine ⟨A', B0, B1, B2, fun X Y Z a b d => ?_⟩
  rw [← h']
  unfold termσ
  beta_reduce
  rw [h]

omit [Fintype C] in
/-- The main triple rows are affine in the marks when `G3` is, in all three marks. -/
theorem mainT_affT' (S : System C ι) (G3 : Fn3 C) (hG : ∀ r s t, AffT (G3 r s t)) (r s t : C) :
    AffT (mainT S G3 r s t) :=
  AffT.const_mul _ (AffT.list_sum perms3 (fun σ X Y Z A B D => termσ G3 r s t X Y Z A B D σ)
    fun σ _ => termσ_affT' G3 hG r s t σ)

/-! ## The data -/

/-- A certificate given by data: the base form and forms of Lemma 4.4 (b). -/
structure FormDataB (C : Type) where
  /-- The forms of the base checker. -/
  fd : FormData C
  /-- The forms of Lemma 4.4 (b). -/
  rb : RootBData C

namespace FormDataB

variable (fb : FormDataB C) (S : System C ι)

/-- `Υ`, the sum of the forms. -/
noncomputable def ups (x : ι → E4) (u : ι → ℝ) : ℝ := fb.fd.ups S x u + fb.rb.upsR S x u

/-- The one-point part. -/
noncomputable def G1 (r : C) (a : ℝ) : ℝ := fb.fd.G1 S r a + fb.rb.G1R r

/-- The pair part. -/
noncomputable def G2 (r s : C) (x a b : ℝ) : ℝ := fb.fd.G2 S r s x a b + fb.rb.G2R S r s x b

/-- The triple part. -/
noncomputable def G3 : Fn3 C := fun r s t X Y Z a b d =>
  fb.fd.G3 S r s t X Y Z a b d + fb.rb.G3R S r s t X Y Z b d

omit [Fintype C] in
theorem mass_one (hpos : ∀ r, 0 < S.h r) (u : ι → ℝ) (hu : ∑ i, u i = 1) :
    ∑ M ∈ univ.filter (fun M => 0 < S.h (S.cls M)), u M = 1 := by
  rw [filter_true_of_mem fun M _ => hpos _, hu]

/-- **`Υ` over points.** -/
theorem ups_eq (hpos : ∀ r, 0 < S.h r) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (u : ι → ℝ) (hu : ∑ i, u i = 1) :
    fb.ups S x u = ∑ i, fb.G1 S (S.cls i) (u i)
      + sum2 (fun i j => fb.G2 S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j))
      + sum3 (at3 S (fb.G3 S) x u) := by
  unfold ups
  rw [fb.fd.ups_eq S hpos x hx u hu, fb.rb.upsR_eq S x hx u (mass_one S hpos u hu)]
  have h3 : sum3 (at3 S (fb.G3 S) x u) = sum3 (at3 S (fb.fd.G3 S) x u)
      + sum3 (fun i j l => fb.rb.G3R S (S.cls i) (S.cls j) (S.cls l) (inner ℝ (x i) (x j))
          (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) (u j) (u l)) := by
    rw [← sum3_add]; rfl
  rw [h3]
  simp only [G1, G2, sum_add_distrib, sum2_add]
  ring

/-- **`Υ` is a certificate** when its matrices are positive semidefinite. -/
theorem isCertificateF (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < fb.fd.K, (fb.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fb.fd.nr α r → (fb.fd.Fm α r k).PosSemidef)
    (hFB : ∀ r k, k < fb.rb.nb r → (fb.rb.FBm S r k).PosSemidef) :
    IsCertificateF S (fb.ups S) := by
  obtain ⟨ts, hts, hsum⟩ := fb.fd.isCertificateF S hpos hQ hF
  refine ⟨ts ++ fb.rb.termsR S, fun t ht => ?_, fun x u => ?_⟩
  · rcases List.mem_append.mp ht with h | h
    · exact hts t h
    · unfold RootBData.termsR at h
      obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      exact IsTermF.rootB r k _ _ (hFB r k (List.mem_range.mp hk)) _
  · rw [List.map_append, List.sum_append, ← hsum]
    rfl

/-! ## Affine parts -/

omit [Fintype C] [Fintype ι] in
theorem G2R_aff (r s : C) (x b : ℝ) :
    fb.rb.G2R S r s x b = fb.rb.G2R S r s x 0 + b * (fb.rb.G2R S r s x 1 - fb.rb.G2R S r s x 0) := by
  unfold RootBData.G2R
  simp only [sum_add_distrib, ← mul_sum, zero_mul, one_mul, add_zero]
  ring

omit [Fintype C] [Fintype ι] in
theorem G2_affP (r s : C) : AffP (fb.G2 S r s) := by
  obtain ⟨A, B1, B2, h⟩ := fb.fd.G2_affP S r s
  refine ⟨fun y => A y + fb.rb.G2R S r s y 0, B1,
    fun y => B2 y + (fb.rb.G2R S r s y 1 - fb.rb.G2R S r s y 0), fun y a b => ?_⟩
  unfold G2
  rw [h, G2R_aff]
  ring

omit [Fintype C] [Fintype ι] in
theorem G3R_aff (r s t : C) (X Y Z b d : ℝ) :
    fb.rb.G3R S r s t X Y Z b d = fb.rb.G3R S r s t X Y Z 0 0
      + b * (fb.rb.G3R S r s t X Y Z 1 0 - fb.rb.G3R S r s t X Y Z 0 0)
      + d * (fb.rb.G3R S r s t X Y Z 0 1 - fb.rb.G3R S r s t X Y Z 0 0) := by
  unfold RootBData.G3R
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, zero_mul, one_mul, add_zero]
  ring

omit [Fintype C] [Fintype ι] in
/-- `G3` is affine in the marks of all three points. -/
theorem G3_affT (r s t : C) : AffT (fb.G3 S r s t) := by
  obtain ⟨K0, K1, h⟩ := fb.fd.G3_aff S r s t
  refine ⟨fun X Y Z => K0 X Y Z + fb.rb.G3R S r s t X Y Z 0 0, K1,
    fun X Y Z => fb.rb.G3R S r s t X Y Z 1 0 - fb.rb.G3R S r s t X Y Z 0 0,
    fun X Y Z => fb.rb.G3R S r s t X Y Z 0 1 - fb.rb.G3R S r s t X Y Z 0 0,
    fun X Y Z a b d => ?_⟩
  unfold G3
  rw [h, G3R_aff]
  ring

end FormDataB

/-! ## Rows, identity, domains, bounds -/

/-- The pair rows of a certificate `FormDataB`. -/
noncomputable def pairRowsB (S : System C ι) (fb : FormDataB C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ) : List (PairRow C) :=
  M.ps.map fun p => ⟨p.1, p.2, fun y a b => mainP S (fb.G2 S) p.1 p.2 y a b + M.movP p y a b,
    Dp p, Lp p⟩

/-- The triple rows of a certificate `FormDataB`. -/
noncomputable def tripleRowsB (S : System C ι) (fb : FormDataB C) (M : MoveData C)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) :
    List (TripleRow C) :=
  M.ts.map fun t => ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
    mainT S (fb.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩

/-- The pair row of type `p`. -/
noncomputable def rowPB (S : System C ι) (fb : FormDataB C) (M : MoveData C) (p : C × C) :
    ℝ → ℝ → ℝ → ℝ := fun y a b => mainP S (fb.G2 S) p.1 p.2 y a b + M.movP p y a b

/-- The triple row of type `t`. -/
noncomputable def rowTB (S : System C ι) (fb : FormDataB C) (M : MoveData C) (t : C × C × C) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y Z A B D =>
  mainT S (fb.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D

omit [Fintype C] [Fintype ι] in
theorem FormDataB.G1_affine (fb : FormDataB C) (S : System C ι) (r : C) (a : ℝ) :
    fb.G1 S r a = fb.G1 S r 0 + a * (fb.G1 S r 1 - fb.G1 S r 0) := by
  unfold FormDataB.G1
  rw [fb.fd.G1_affine S r a]
  ring

/-- **The identity (4.3)** for a certificate `FormDataB`. -/
theorem rowIdentity_ofB (S : System C ι) (fb : FormDataB C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fb.G1 S q 0)
    (hS : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fb.G1 S q 1 - fb.G1 S q 0 + M.lam) :
    RowIdentity S (fb.ups S) c (pairRowsB S fb M Dp Lp) (tripleRowsB S fb M Dt Lt) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun x u hx hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    exact hP p hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    exact hT t ht
  obtain ⟨_, hu1⟩ := hu
  rw [fb.ups_eq S hpos x hx u hu1]
  unfold pairRowsB tripleRowsB
  rw [List.map_map, List.map_map]
  have eP : ∀ p : C × C, S.pairMean ⟨p.1, p.2, fun y a b => mainP S (fb.G2 S) p.1 p.2 y a b
      + M.movP p y a b, Dp p, Lp p⟩ x u = meanP S (mainP S (fb.G2 S) p.1 p.2) p.1 p.2 x u
        + meanP S (M.movP p) p.1 p.2 x u := fun p => meanP_add S _ _ _ _ x u
  have eT : ∀ t : C × C × C, S.tripleMean ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
      mainT S (fb.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩ x u =
        meanT S (mainT S (fb.G3 S) t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 x u
        + meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u := fun t => meanT_add S _ _ _ _ _ x u
  simp only [Function.comp_def]
  rw [List.map_congr_left fun p _ => eP p, List.map_congr_left fun t _ => eT t, list_sum_add,
    list_sum_add, sum_meanP_main S (fb.G2 S) M.ps hWP x u, sum_meanT_main S (fb.G3 S) M.ts hWT x u]
  have hmov := moved_total M S x u hP hT hside hW hu1
  have hG1 : ∑ i, fb.G1 S (S.cls i) (u i) = ∑ q, ncl S.cls q * fb.G1 S q 0
      + ∑ q, ucl S.cls u q * (fb.G1 S q 1 - fb.G1 S q 0) := by
    simp_rw [fb.G1_affine S _ (u _)]
    rw [sum_add_distrib, sum_cls S.cls (fun q => fb.G1 S q 0),
      sum_cls_u S.cls u (fun q => fb.G1 S q 1 - fb.G1 S q 0)]
  have hq : ∀ q, (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
      ucl S.cls u q * (fb.G1 S q 1 - fb.G1 S q 0) + M.lam * ucl S.cls u q := by
    intro q
    by_cases hn : ncl S.cls q = 0
    · rw [ucl_eq_zero S.cls u q hn]; simp
    · have e : (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
          (shC M q - mgC M q) / ncl S.cls q * ucl S.cls u q := by ring
      rw [e, hS q hn]
      ring
  rw [sum_congr rfl fun q _ => hq q, sum_add_distrib, ← mul_sum, sum_ucl, hu1] at hmov
  linear_combination hG1 - hmov - hc

omit [Fintype C] in
/-- The sets `pairD`, `tripleD` contain `𝒟_τ(𝒮)` when `cap` bounds the caps of `S`. -/
theorem domainsContain_ofB [Finite C] (S : System C ι) (hS : S.MarksOK) (fb : FormDataB C)
    (M : MoveData C) (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b) :
    DomainsContain S (pairRowsB S fb M (pairD S.h cap) Lp)
      (tripleRowsB S fb M (tripleD S.h cap) Lt) := by
  -- the sets do not depend on the forms: they are those of `domainsContain_of`
  have h := domainsContain_of S hS fb.fd M cap Lp Lt hβ
  constructor
  · intro ρ hρ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    exact h.1 ⟨p.1, p.2, fun y a b => mainP S (fb.fd.G2 S) p.1 p.2 y a b + M.movP p y a b,
      pairD S.h cap p, Lp p⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro ρ hρ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    exact h.2 ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
      mainT S (fb.fd.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D,
      tripleD S.h cap t, Lt t⟩ (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- **The row bounds from the charts.** -/
theorem rowsBounded_ofB (S : System C ι) (fb : FormDataB C) (M : MoveData C) (b w : C → C → ℝ)
    (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (hfl : ∀ t p, AffP (M.flow t p))
    (hP : ∀ p ∈ M.ps, PairCharts (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1) (Lp p)
      (rowPB S fb M p))
    (hT : ∀ t ∈ M.ts, TripleCharts (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1) (b t.1 t.2.2)
      (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2)
      (w t.2.2 t.2.1) (Lt t) (rowTB S fb M t)) :
    RowsBounded (pairRowsB S fb M (pairD S.h (capA b w)) Lp)
      (tripleRowsB S fb M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B1, B2, hR⟩ := AffP.add (mainP_affP S (fb.G2 S) (fb.G2_affP S) p.1 p.2)
      (movP_affP M hfl p)
    obtain ⟨hV, hA, hB⟩ := hP p hp
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -, hy0, hy1⟩ := hd
    exact pair_le _ _ _ _ _ _ (rowPB S fb M p) A B1 B2 hR hV hA hB _ _ _ ha0 ha1 hb0 hb1 hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B0, B1, B2, hR⟩ := AffT.add (mainT_affT' S (fb.G3 S) (fb.G3_affT S) t.1 t.2.1 t.2.2)
      (movT_affT M S hfl t)
    obtain ⟨ha, hb, hd', -, hX, hY, hZ, hg⟩ := hd
    exact triple_le _ _ _ _ _ _ _ _ _ _ _ _ _ (rowTB S fb M t) A B0 B1 B2 hR (hT t ht) _ _ _ _ _ _
      ha hb hd' hX hY hZ hg

/-- **`MarkedData` for a certificate `FormDataB`.** -/
theorem markedData_ofB (S : System C ι) (hS : S.MarksOK) (fb : FormDataB C) (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < fb.fd.K, (fb.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fb.fd.nr α r → (fb.fd.Fm α r k).PosSemidef)
    (hFB : ∀ r k, k < fb.rb.nb r → (fb.rb.FBm S r k).PosSemidef)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fb.G1 S q 0)
    (hS1 : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fb.G1 S q 1 - fb.G1 S q 0 + M.lam)
    (hR : RowsBounded (pairRowsB S fb M (pairD S.h cap) Lp)
      (tripleRowsB S fb M (tripleD S.h cap) Lt))
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    MarkedData S (fb.ups S) c (pairRowsB S fb M (pairD S.h cap) Lp)
      (tripleRowsB S fb M (tripleD S.h cap) Lt) := by
  refine ⟨fb.isCertificateF S hpos hQ hF hFB,
    rowIdentity_ofB S fb M _ Lp _ Lt c hpos hP hT hWP hWT hside hW hc hS1,
    domainsContain_ofB S hS fb M cap Lp Lt hβ, hR, ?_⟩
  unfold BoundNegative pairRowsB tripleRowsB
  simpa only [List.map_map, Function.comp_def] using hN

end D4Packing.MarkedBridge
