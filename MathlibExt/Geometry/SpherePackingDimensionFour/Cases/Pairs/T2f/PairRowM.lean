/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairRowPoly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.PairCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel

/-!
# Mean-mode pair rows as coefficient lists (BB7-T2f G4c)

`Ordinary/PairRowPoly.lean` writes a pair row `rowP = mainP (G2) + movP` of a certificate as
`A(y) + B₁(y) a + B₂(y) b` with computable rational lists (`rowP_eq`). A mean-mode certificate with
mark moments (`FormDataM`, `G2M`) and product transfers (`mdK`, flows `+ κ a b`) has one more term
`W(y) a b`:

* `g2W`, `G2M_eq`: the `a b` part of `G2M r s` is `Σ_k V_k(r, s) Z_k(y) − Σ_k V_k(r, r)` plus the
  moments' `Σ_m (A_m(r, s) − d_m(r))` (a rational `mc`, given);
* `rowW`, `rowPM_eq`: the pair row of `FormDataM` and `mdK T κ` is
  `A + B₁ a + B₂ b + W a b` with `A, B₁, B₂` the lists of `rowP_eq` and `W = rowW`;
* `kap_ind_sum`: the `κ` part of `W` from a decidable check that `κ_{t,p} ≠ 0` only on sides;
* `rowPM_R`: the row is `UVRow.R` of an integer row (`UVRow`, `ChartsUVKernel.lean`) whose lists are
  `q` times the rational lists (a decidable check `listsOK`), so the `u v` charts of the integer row
  are charts of the Lean row.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2f.PairRowM

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2f.PairCh
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `Σ_{k < K} V_{k+1}(r, r)`. -/
def vsum (fd : FormData C) (r : C) : ℚ := ∑ k ∈ range fd.K, ((fd.Vq (k + 1) r r : ℤ) : ℚ)

/-- The coefficient list of `a b` in `G2M r s` (mean mode), with the moments' constant `mc`. -/
def g2W (fd : FormData C) (r s : C) (mc : ℚ) : List ℚ :=
  QPoly.add (zsum fd.K fun k => fd.Vq (k + 1) r s) [mc - vsum fd r]

omit [Fintype C] [Fintype ι] in
/-- **`G2M` (mean mode) as coefficient lists.** -/
theorem G2M_eq (D : FormDataM C) (hm : D.mode = .mean) (S : System C ι) {hinv : ℚ} {r : C}
    (hh : (hinv : ℝ) = 1 / S.h r) (s : C) {mc : ℚ}
    (hmc : (D.moms.map fun m => ((m.A r s : ℝ) - m.d r)).sum = mc) (x a b : ℝ) :
    D.G2M S r s x a b = QPoly.ev (g2A D.fd r s) x + a * QPoly.ev (g2Ba D.fd hinv r s) x
      + b * QPoly.ev (g2Bb D.fd r s) x + a * b * QPoly.ev (g2W D.fd r s mc) x := by
  have hc : ∀ k, D.g2c k r s x a b =
      ((D.fd.Vq k r s : ℝ) * D4Packing.Engine.Zk k x - D.fd.Vq k r r) * a * b := by
    intro k; simp only [FormDataM.g2c, hm]
  have hm2 : (D.moms.map fun m => ((m.A r s : ℝ) - m.d r) * a * b).sum = mc * a * b := by
    rw [← hmc]; simp only [List.sum_map_mul_right]
  unfold FormDataM.G2M
  rw [G2_eq D.fd S hh, sum_congr rfl fun k _ => hc (k + 1), hm2]
  simp only [g2W, vsum, QPoly.ev_add, ev_zsum, QPoly.ev_cons, QPoly.ev_nil]
  push_cast
  simp only [sub_mul, sum_sub_distrib, ← sum_mul]
  rw [show (∑ k ∈ range D.fd.K, (D.fd.Vq (k + 1) r s : ℝ) * D4Packing.Engine.Zk (k + 1) x) =
    ∑ k ∈ range D.fd.K, D4Packing.Engine.Zk (k + 1) x * (D.fd.Vq (k + 1) r s : ℝ) from
    sum_congr rfl fun _ _ => mul_comm _ _]
  ring

/-- The coefficient list of `a b` in the pair row `(r, s)`: `c (W_rs + W_sr) + κ_s`. -/
def rowW (fd : FormData C) (c : ℚ) (r s : C) (m1 m2 ks : ℚ) : List ℚ :=
  QPoly.add (QPoly.smul c (QPoly.add (g2W fd r s m1) (g2W fd s r m2))) [ks]

variable {c : ℕ}

/-- **The pair row of a mean-mode certificate with product transfers, as coefficient lists.** -/
theorem rowPM_eq (D : FormDataM (Fin c)) (hm : D.mode = .mean) (S : System (Fin c) ι)
    (T : FileTab c) (hfd : D.fd = T.fd) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (p : Fin c × Fin c) {Dd : PairRowData} (hD : Dd.Spec S T.md p) {m1 m2 ks : ℚ}
    (hm1 : (D.moms.map fun m => ((m.A p.1 p.2 : ℝ) - m.d p.1)).sum = m1)
    (hm2 : (D.moms.map fun m => ((m.A p.2 p.1 : ℝ) - m.d p.2)).sum = m2)
    (hk : (T.ts.map fun t => ind (cntS t p ≠ 0) * (κ t p : ℝ)).sum = ks) (y a b : ℝ) :
    mainP S (D.G2M S) p.1 p.2 y a b + (mdK T κ).movP p y a b =
      QPoly.ev (rowA T.fd Dd p.1 p.2) y + a * QPoly.ev (rowB1 T.fd Dd p.1 p.2) y
        + b * QPoly.ev (rowB2 T.fd Dd p.1 p.2) y
        + a * b * QPoly.ev (rowW T.fd Dd.c p.1 p.2 m1 m2 ks) y := by
  rw [movP_mdK, hk, mainP, MoveData.movP, hD.hc, hD.hsh, hD.hE, hD.hF,
    G2M_eq D hm S hD.hh1 p.2 hm1, G2M_eq D hm S hD.hh2 p.1 hm2, hfd]
  simp only [rowA, rowB1, rowB2, rowW, QPoly.ev_add, QPoly.ev_smul, QPoly.ev_cons, QPoly.ev_nil]
  push_cast
  ring

/-- `κ_{t,p} ≠ 0` only when `p` is a side of `t` (decidable). -/
def kapOnSides (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) : Prop :=
  ∀ t p, κ t p ≠ 0 → p ∈ FileTab.sidesL t

instance (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) : Decidable (kapOnSides κ) := by
  unfold kapOnSides; infer_instance

theorem kap_ind_sum (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ) (hκ : kapOnSides κ)
    (L : List (Fin c × Fin c × Fin c)) (p : Fin c × Fin c) :
    (L.map fun t => ind (cntS t p ≠ 0) * (κ t p : ℝ)).sum = ((L.map fun t => κ t p).sum : ℚ) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
    congr 1
    by_cases h0 : κ t p = 0
    · simp [h0]
    · simp [ind, FileTab.cntS_ne_zero (hκ t p h0)]

/-! ### The integer row -/

theorem ev1_eq (l : List ℤ) (y : ℝ) : D4Packing.Scalar.ev1 l y = PackedBernstein.IPoly.ev l y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [D4Packing.Scalar.ev1, D4Packing.Scalar.pv, PackedBernstein.IPoly.ev_cons] at ih ⊢
    rw [ih]

/-- The integer row `r` is `Q` times the rational lists `A, B₁, B₂, W` (decidable). -/
def ListsOK (Q : ℕ) (A B1 B2 W : List ℚ) (r : UVK.UVRow) : Prop :=
  0 < Q ∧ r.q = Q ∧ QPoly.IsZ Q A ∧ QPoly.IsZ Q B1 ∧ QPoly.IsZ Q B2 ∧ QPoly.IsZ Q W ∧
    r.A = QPoly.toZ A Q ∧ r.B1 = QPoly.toZ B1 Q ∧ r.B2 = QPoly.toZ B2 Q ∧ r.W = QPoly.toZ W Q

instance (Q : ℕ) (A B1 B2 W : List ℚ) (r : UVK.UVRow) : Decidable (ListsOK Q A B1 B2 W r) := by
  unfold ListsOK QPoly.IsZ; infer_instance

theorem R_eq_of {Q : ℕ} {A B1 B2 W : List ℚ} {r : UVK.UVRow} (h : ListsOK Q A B1 B2 W r)
    (y a b : ℝ) :
    r.R y a b = QPoly.ev A y + a * QPoly.ev B1 y + b * QPoly.ev B2 y + a * b * QPoly.ev W y := by
  obtain ⟨hQ, hq, hA, hB1, hB2, hW, eA, eB1, eB2, eW⟩ := h
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [UVK.UVRow.R, ev1_eq, eA, eB1, eB2, eW, hq, QPoly.ev_toZ hA, QPoly.ev_toZ hB1,
    QPoly.ev_toZ hB2, QPoly.ev_toZ hW, Int.cast_natCast]
  field_simp

/-- **The mean-mode pair row is the row of an integer `u v` row**: with the lists checked by
`ListsOK`, the charts of `r` (`UVK.UVRow.pairChartsUVK_of`) bound the Lean row. -/
theorem rowPM_R (D : FormDataM (Fin c)) (hm : D.mode = .mean) (S : System (Fin c) ι)
    (T : FileTab c) (hfd : D.fd = T.fd) (κ : Fin c × Fin c × Fin c → Fin c × Fin c → ℚ)
    (hκ : kapOnSides κ) (p : Fin c × Fin c) {Dd : PairRowData} (hD : Dd.Spec S T.md p)
    {m1 m2 : ℚ}
    (hm1 : (D.moms.map fun m => ((m.A p.1 p.2 : ℝ) - m.d p.1)).sum = m1)
    (hm2 : (D.moms.map fun m => ((m.A p.2 p.1 : ℝ) - m.d p.2)).sum = m2)
    {Q : ℕ} {r : UVK.UVRow}
    (h : ListsOK Q (rowA T.fd Dd p.1 p.2) (rowB1 T.fd Dd p.1 p.2) (rowB2 T.fd Dd p.1 p.2)
      (rowW T.fd Dd.c p.1 p.2 m1 m2 (T.ts.map fun t => κ t p).sum) r) (y a b : ℝ) :
    mainP S (D.G2M S) p.1 p.2 y a b + (mdK T κ).movP p y a b = r.R y a b := by
  rw [rowPM_eq D hm S T hfd κ p hD hm1 hm2 (kap_ind_sum κ hκ T.ts p), R_eq_of h]

end D4Packing.CasePairs.T2f.PairRowM
