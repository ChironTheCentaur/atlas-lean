/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.MeanMode

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

/-!
# The marked-certificate bridge: certificates in the mean mode, with discounts and moments

`FormDataM` extends `FormData` (random forms `Q_k`, three-point forms `F_{α,r,k}`) by the deposit's
modes and moments (`checker/marked/two_class/products.py` `Certificate`, `fixed_steps/lower23.py`):

* `Mode.random`: the forms `Q_k` are the random forms of Lemma 4.3 (`FormData` as it stands);
* `Mode.disc δ`: they are the discount forms of Lemma C.1 (b) with discounts `δ_{k,r}`;
* `Mode.mean`: they are the mean forms of Lemma 4.3;
* `moms`: mark moments with coefficients by class (`ClassPoly2`), each nonnegative on `𝒰`.

`Υ` is the sum of the terms (`FormDataM.ups`). On marks of sum `1` it is
`c0 + Σ_i G1M + Σ_{i ≠ j} G2M + Σ G3` with `G1M` affine in the mark (`FormDataM.decomp`): the
random mode is the affine part of the mean mode, so `G1M` is `FormData.G1` plus the discounts'
`− δ_{k,r} V_k(r, r) a` and the moments' `(b_r + d_r) a`, and `G2M` is `FormData.G2` plus the mean
forms' `(V_k(r, s) Z_k(x) − V_k(r, r)) a b` and the moments' `(A_{rs} − d_r) a b`. The triple part is
`FormData.G3`, unchanged. `markedData_ofM` is `markedData_of` for these certificates.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The kind of the forms `Q_k`: random, discount (with `δ_{k,r}`), or mean. -/
inductive Mode (C : Type) where
  | random
  | disc (δ : ℕ → C → ℚ)
  | mean

/-- A certificate given by data with a mode and mark moments. -/
structure FormDataM (C : Type) where
  /-- The forms `Q_k` and `F_{α,r,k}`. -/
  fd : FormData C
  /-- The kind of the forms `Q_k`. -/
  mode : Mode C
  /-- The mark moments. -/
  moms : List (ClassPoly2 C)

namespace FormData

variable (fd : FormData C)

/-- `V_k(r, s) = Q[r′, s′] − Q[r′, s] − Q[r, s′] + Q[r, s]` (C.2) from the data. -/
def Vq (k : ℕ) (r s : C) : ℤ :=
  fd.Q k (r, true) (s, true) - fd.Q k (r, true) (s, false) - fd.Q k (r, false) (s, true)
    + fd.Q k (r, false) (s, false)

theorem V_eq (S : System C ι) (hpos : ∀ r, 0 < S.h r) (k : ℕ) (r s : C) :
    S.V (fd.Qm S k) r s (hpos r) (hpos s) = fd.Vq k r s := by
  simp only [System.V, Qm, System.marked, System.plain, Vq]
  push_cast; ring

/-- The three-point forms of the certificate. -/
noncomputable def rootTerms (S : System C ι) : List ((ι → E4) → (ι → ℝ) → ℝ) :=
  ([0, 1] : List (Fin 2)).flatMap fun α => (univ : Finset C).toList.flatMap fun r =>
    (List.range (fd.nr α r)).map fun k =>
      S.RootA r α k (fd.deg α r) (fd.Fm α r k) (fun _ => 1)

theorem terms_eq (S : System C ι) :
    fd.terms S = ((List.range fd.K).map fun k => S.Grand (k + 1) (fd.Qm S (k + 1))) ++
      fd.rootTerms S := rfl

end FormData

namespace FormDataM

variable (D : FormDataM C) (S : System C ι)

/-- The form of degree `k` in the certificate's mode. -/
noncomputable def gform (k : ℕ) : (ι → E4) → (ι → ℝ) → ℝ :=
  match D.mode with
  | .random => S.Grand k (D.fd.Qm S k)
  | .disc δ => S.Gdisc k (D.fd.Qm S k) (fun r => (δ k r : ℝ))
  | .mean => S.Gmean k (D.fd.Qm S k)

/-- The terms of the certificate: the forms `Q_k`, the three-point forms and the moments. -/
noncomputable def terms : List ((ι → E4) → (ι → ℝ) → ℝ) :=
  ((List.range D.fd.K).map fun k => D.gform S (k + 1)) ++ D.fd.rootTerms S ++
    D.moms.map fun m _ u => m.eval S u

/-- `Υ`, the sum of the terms. -/
noncomputable def ups (x : ι → E4) (u : ι → ℝ) : ℝ := ((D.terms S).map fun t => t x u).sum

/-- The one-point correction of the form of degree `k` against the random form. -/
noncomputable def g1c (k : ℕ) (r : C) (a : ℝ) : ℝ :=
  match D.mode with
  | .disc δ => - ((δ k r : ℝ) * (D.fd.Vq k r r : ℝ)) * a
  | _ => 0

/-- The pair correction of the form of degree `k` against the random form. -/
noncomputable def g2c (k : ℕ) (r s : C) (y a b : ℝ) : ℝ :=
  match D.mode with
  | .mean => ((D.fd.Vq k r s : ℝ) * D4Packing.Engine.Zk k y - D.fd.Vq k r r) * a * b
  | _ => 0

/-- **The one-point part**, affine in the mark. -/
noncomputable def G1M (q : C) (a : ℝ) : ℝ :=
  D.fd.G1 S q a + ∑ k ∈ range D.fd.K, D.g1c (k + 1) q a
    + (D.moms.map fun m => ((m.e q : ℝ) + (m.b q : ℝ) * a + (m.d q : ℝ) * a)).sum

/-- **The pair part.** -/
noncomputable def G2M (r s : C) (y a b : ℝ) : ℝ :=
  D.fd.G2 S r s y a b + ∑ k ∈ range D.fd.K, D.g2c (k + 1) r s y a b
    + (D.moms.map fun m => ((m.A r s : ℝ) - m.d r) * a * b).sum

/-- The constant of the decomposition: the moments' constants. -/
noncomputable def c0 : ℝ := (D.moms.map fun m => (m.c0 : ℝ)).sum

theorem ups_eq_sum (x : ι → E4) (u : ι → ℝ) :
    D.ups S x u = D.fd.ups S x u + ∑ k ∈ range D.fd.K,
        (D.gform S (k + 1) x u - S.Grand (k + 1) (D.fd.Qm S (k + 1)) x u)
      + (D.moms.map fun m => m.eval S u).sum := by
  unfold ups terms FormData.ups
  rw [FormData.terms_eq]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [list_range_sum, list_range_sum, sum_sub_distrib]
  ring

/-- The list version of `Decomp.sum`. -/
theorem decomp_list {κ : Type} (L : List κ) {Υ : κ → (ι → E4) → (ι → ℝ) → ℝ} {c : κ → ℝ}
    {g1 : κ → C → ℝ → ℝ} {g2 : κ → C → C → ℝ → ℝ → ℝ → ℝ} {g3 : κ → Fn3 C}
    (h : ∀ k ∈ L, Decomp S (Υ k) (c k) (g1 k) (g2 k) (g3 k)) :
    Decomp S (fun x u => (L.map fun k => Υ k x u).sum) (L.map c).sum
      (fun q a => (L.map fun k => g1 k q a).sum)
      (fun r s y a b => (L.map fun k => g2 k r s y a b).sum)
      (fun r s t X Y Z A B D => (L.map fun k => g3 k r s t X Y Z A B D).sum) := by
  induction L with
  | nil =>
    exact Decomp.zero.congr (fun _ _ => by simp) (by simp) (fun _ _ => by simp)
      (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ _ => by simp)
  | cons a L ih =>
    have := (h a (List.mem_cons_self ..)).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact this.congr (fun _ _ => by simp) (by simp) (fun _ _ => by simp)
      (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ _ => by simp)

theorem affine1_list {κ : Type} (L : List κ) {g1 : κ → C → ℝ → ℝ}
    (h : ∀ k ∈ L, Affine1 (g1 k)) : Affine1 (fun q a => (L.map fun k => g1 k q a).sum) := by
  induction L with
  | nil => intro q a; simp
  | cons b L ih =>
    intro q a
    have e := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) q a
    simp only [List.map_cons, List.sum_cons] at e ⊢
    rw [e, h b (List.mem_cons_self ..) q a]
    ring

variable (hpos : ∀ r, 0 < S.h r)

include hpos in
/-- The form of degree `k` minus the random form, over points. -/
theorem decomp_corr (k : ℕ) :
    Decomp S (fun x u => D.gform S k x u - S.Grand k (D.fd.Qm S k) x u) 0 (D.g1c k)
      (D.g2c k) (fun _ _ _ _ _ _ _ _ _ => 0) := by
  rcases hm : D.mode with _ | δ | _
  · refine Decomp.zero.congr (fun x u => ?_) rfl (fun q a => ?_) (fun _ _ _ _ _ => ?_)
      (fun _ _ _ _ _ _ _ _ _ => rfl)
    · simp [gform, hm]
    · simp [g1c, hm]
    · simp [g2c, hm]
  · refine (decomp_lin S fun r => - ((δ k r : ℝ) * (D.fd.Vq k r r : ℝ))).congr (fun x u => ?_)
      rfl (fun q a => ?_) (fun _ _ _ _ _ => ?_) (fun _ _ _ _ _ _ _ _ _ => rfl)
    · simp only [gform, hm]
      rw [gdisc_eq S hpos, add_sub_cancel_left]
      exact sum_congr rfl fun i _ => by rw [FormData.V_eq]
    · simp [g1c, hm]
    · simp [g2c, hm]
  · have h := (decomp_gmean_aff S hpos k (D.fd.Qm S k)).add
      ((decomp_grand S hpos k (D.fd.Qm S k)).smul (-1))
    refine h.congr (fun x u => ?_) (by ring) (fun q a => ?_) (fun r s y a b => ?_)
      (fun _ _ _ _ _ _ _ _ _ => by ring)
    · simp only [gform, hm]; ring
    · simp only [g1c, hm]; ring
    · simp only [g2c, hm, FormData.Vq, pq, FormData.Qm, mkd, System.marked, System.plain]
      push_cast; ring

include hpos in
/-- **`Υ` over points**, with an affine one-point part. -/
theorem decomp : Decomp S (D.ups S) D.c0 (D.G1M S) (D.G2M S) (D.fd.G3 S) := by
  have h1 := D.fd.decomp_ups S hpos
  have h2 := Decomp.sum (S := S) (range D.fd.K) (fun k _ => D.decomp_corr S hpos (k + 1))
  have h3 := decomp_list S D.moms (fun m _ => m.decomp S)
  refine ((h1.add h2).add h3).congr (fun x u => D.ups_eq_sum S x u) ?_ (fun q a => ?_)
    (fun r s y a b => ?_) (fun r s t X Y Z A B D' => ?_)
  · simp [c0]
  · rfl
  · rfl
  · simp

theorem affine1_G1M : Affine1 (D.G1M S) := by
  refine ((D.fd.affine1_G1 S).add ?_).add ?_
  · refine Affine1.sum _ fun k _ => ?_
    intro q a
    unfold g1c
    rcases D.mode with _ | δ | _ <;> simp only <;> ring
  · exact affine1_list D.moms fun m _ q a => by ring

/-! ## The certificate -/

include hpos in
/-- **`Υ` is a certificate**: the matrices positive semidefinite, the moments nonnegative on `𝒰`,
and in the discount mode the conditions of Lemma C.1 (b). -/
theorem isCertificateF
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, D.mode = .disc δ → CapsS3 S ∧ ∀ k < D.fd.K, S.DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hM : ∀ m ∈ D.moms, ∀ u ∈ S.U, 0 ≤ m.eval S u) :
    IsCertificateF S (D.ups S) := by
  refine ⟨D.terms S, fun t ht => ?_, fun x u => rfl⟩
  unfold terms at ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp hk
      have hQk := (hQ k hk').submatrix fun l : S.Lab => l.1
      unfold gform
      rcases hm : D.mode with _ | δ | _
      · exact .globalRand (k + 1) (by omega) _ hQk
      · obtain ⟨h3, hδ⟩ := hD δ hm
        exact .globalDisc (k + 1) (by omega) _ hQk _ (hδ k hk') h3
      · exact .globalMean (k + 1) (by omega) _ hQk
    · obtain ⟨α, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      exact .rootA r α (fun _ => hpos r) k _ _ (hF α r k (List.mem_range.mp hk)) _
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact m.isTermF S (hM m hm)

end FormDataM

/-- The sets `pairD`, `tripleD` contain `𝒟_τ(𝒮)` for the rows of any decomposition. -/
theorem domainsContain_G (S : System C ι) (hS : S.MarksOK) (g2 : C → C → ℝ → ℝ → ℝ → ℝ)
    (g3 : Fn3 C) (M : MoveData C) (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ)
    (Lt : C × C × C → ℝ)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b) :
    DomainsContain S (pairRowsG S g2 M (pairD S.h cap) Lp)
      (tripleRowsG S g3 M (tripleD S.h cap) Lt) := by
  obtain ⟨hP, hT⟩ := domainsContain_of S hS ⟨0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ _ _ _ => 0⟩ M cap Lp Lt hβ
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    have := hP _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    have := hT _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact this

/-- **`MarkedData` for a certificate in the mean mode, with discounts and moments**:
`markedData_of` for `FormDataM`. The pair rows carry `G2M`, the triple rows `FormData.G3`. -/
theorem markedData_ofM (S : System C ι) (hS : S.MarksOK) (D : FormDataM C) (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, D.mode = .disc δ →
      CapsS3 S ∧ ∀ k < D.fd.K, S.DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hM : ∀ m ∈ D.moms, ∀ u ∈ S.U, 0 ≤ m.eval S u)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = D.c0 + ∑ q, ncl S.cls q * D.G1M S q 0)
    (hS1 : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = D.G1M S q 1 - D.G1M S q 0 + M.lam)
    (hR : RowsBounded (pairRowsG S (D.G2M S) M (pairD S.h cap) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h cap) Lt))
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    MarkedData S (D.ups S) c (pairRowsG S (D.G2M S) M (pairD S.h cap) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h cap) Lt) := by
  refine ⟨D.isCertificateF S hpos hQ hF hD hM,
    rowIdentity_of_decomp S (D.decomp S hpos) (D.affine1_G1M S) M _ Lp _ Lt c hP hT hWP hWT
      hside hW hc hS1,
    domainsContain_G S hS _ _ M cap Lp Lt hβ, hR, ?_⟩
  unfold BoundNegative pairRowsG tripleRowsG
  simpa only [List.map_map, Function.comp_def] using hN

end D4Packing.MarkedBridge
