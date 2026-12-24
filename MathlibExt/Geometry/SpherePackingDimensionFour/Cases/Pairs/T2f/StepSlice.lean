/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.SliceAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.KappaCharts

/-!
# The first slice of the pair (26, 24): `StepCertF` from box pieces (BB7-T2f)

Row 1 of `Cert2624F2` is a certificate in the sense of Lemma 6.3 (`StepCertF`): the marks lie in the
box `Ubox` (no floors) and the caps are `capGen`, not the bent caps of the later slices. The slice's
rows are nevertheless the rows of `bentSys` with `ℓ₀ = ℓ = 0` and `γ = 0`, because a row depends on
the system only through its classes and mark bounds, which agree.

* `bound_pairD`, `bound_tripleD`: a pair or triple row bounded on the box piece of its type is bounded
  on the sets `pairD`, `tripleD` with the affine caps `linCap b w`;
* `capGen_le_linCap`: the caps of Lemma 6.3 are at most `linCap b w` on nonnegative marks when
  `κ(a_r, a_s) ≤ b_rs` and the slopes are at most `w`;
* **`stepCertF_of_slice`**: `StepCertF cls26 a v d` from the file's data and these bounds
  (`markedData_ofM` for `sysOf cls26 h (capGen …)`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2f.Step

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairsData D4Packing.CasePairs D4Packing.CasePairs.T2f D4Packing.Cases
open D4Packing.CasePairs.T2f.Kappa D4Packing.MarkedBridge.Charts
open scoped Classical

/-- The affine caps `b_rs + w_rs a + w_sr a'`. -/
def linCap (b w : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) (a a' : ℝ) : ℝ := b r s + w r s * a + w s r * a'

/-- A pair row bounded on its box piece is bounded on `pairD` with the affine caps. -/
theorem bound_pairD {h : Fin 2 → ℝ} {b w : Fin 2 → Fin 2 → ℝ} {r s : Fin 2} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ}
    (H : PairPiece (boxRows ![r, s] h 0) (b r s, ![w r s, w s r]) L R) :
    ∀ d ∈ pairD h (linCap b w) (r, s), R d.1 d.2.1 d.2.2 ≤ L := by
  rintro ⟨y, a, a'⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -, h5, h6⟩
  refine H y ![a, a'] (fun ρ hρ => ?_) h5 (h6.trans (le_of_eq ?_))
  · simp only [boxRows, List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
      List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, ite_self, neg_zero] at hρ
    simp only at h1 h2 h3 h4
    rcases hρ with (rfl | rfl) | (rfl | rfl) <;> simpa [Row.ok, eV]
  · simp [linCap, Cap.val, Fin.sum_univ_two, add_assoc]

/-- A triple row bounded on its box piece is bounded on `tripleD` with the affine caps. -/
theorem bound_tripleD {h : Fin 2 → ℝ} {b w : Fin 2 → Fin 2 → ℝ} {r s t : Fin 2} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : TriplePiece (boxRows3 ![h r, h s, h t])
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 0)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 1)
      (capOf ![b r s, b r t, b s t] (triW (w r s) (w s r) (w r t) (w t r) (w s t) (w t s)) 2)
      L R) :
    ∀ d ∈ tripleD h (linCap b w) (r, s, t),
      R d.1.1 d.1.2.1 d.1.2.2 d.2.1 d.2.2.1 d.2.2.2 ≤ L := by
  rintro ⟨⟨X, Y, Z⟩, a, a', a''⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, -, ⟨c1, c1'⟩, ⟨c2, c2'⟩, ⟨c3, c3'⟩, hg⟩
  simp only at h1 h2 h3 h4 h5 h6
  refine H X Y Z ![a, a', a''] (fun ρ hρ => ?_) c1 (c1'.trans (le_of_eq ?_)) c2
    (c2'.trans (le_of_eq ?_)) c3 (c3'.trans (le_of_eq ?_)) hg
  · simp only [boxRows3, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Row.ok, eV]
  all_goals simp [linCap, capOf, triW, Cap.val, Fin.sum_univ_three, add_assoc]

/-- The caps of Lemma 6.3 under the affine caps with larger constants and slopes. -/
theorem capGen_le_linCap {v : Fin 2 → ℝ} {b b' w w' : Fin 2 → Fin 2 → ℝ}
    (hb : ∀ r s, b r s ≤ b' r s) (hw : ∀ r s, w r s ≤ w' r s) (r s : Fin 2) {a a' : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') : capGen v b w r s a a' ≤ linCap b' w' r s a a' := by
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact add_le_add (add_le_add (hb r s) (mul_le_mul_of_nonneg_right (hw r s) ha))
    (mul_le_mul_of_nonneg_right (hw s r) ha')

/-- Without floors the mark set of a slice is the box of Lemma 6.3. -/
theorem ubox_sub_ufl (h : Fin 2 → ℝ) : Ubox cls26 h ⊆ Ufl h 0 0 := fun _ hu =>
  ⟨hu, le_min (hu.1 _).1 (hu.1 _).1, (hu.1 i24).1.trans (le_max_left _ _)⟩

/-- **The first slice as `StepCertF`.** The file's mark bounds `h`, caps `b`, `w` above those of
Lemma 6.3, the mean-mode certificate `D` with moved terms `M`, the row bounds on `pairD` and `tripleD`
with the affine caps, and `C + Σ L < 0`; all rows are written with `bentSys h 0 0 b w γ`, as the
slice's data modules state them. -/
theorem stepCertF_of_slice (a v d : Fin 2 → ℝ) (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ)
    (hstep : ∀ r, stepH a v d r ≤ h r ∧ h r ≤ 1)
    (hb : ∀ r s, kapA a r s ≤ b r s) (hw : ∀ r s, slopeW a (stepV a v d) d r s ≤ w r s)
    (D : FormDataM (Fin 2)) (M : MoveData (Fin 2)) (Lp : Fin 2 × Fin 2 → ℝ)
    (Lt : Fin 2 × Fin 2 × Fin 2 → ℝ) (c : ℝ) (hpos : ∀ r, 0 < h r)
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : D.mode = .mean)
    (hM : ∀ m ∈ D.moms, ∀ u ∈ (bentSys h 0 0 b w γ).U, 0 ≤ m.eval (bentSys h 0 0 b w γ) u)
    (hPs : M.ps = T2d.psM2) (hTs : M.ts = T2d.tsM2)
    (hc : c + M.lam =
      D.c0 + ∑ q, MarkedBridge.ncl cls26 q * D.G1M (bentSys h 0 0 b w γ) q 0)
    (hS1 : ∀ q, MarkedBridge.ncl cls26 q ≠ 0 →
      (shC M q - mgC M q) / MarkedBridge.ncl cls26 q =
        D.G1M (bentSys h 0 0 b w γ) q 1 - D.G1M (bentSys h 0 0 b w γ) q 0 + M.lam)
    (hPB : ∀ p ∈ M.ps, ∀ e ∈ pairD h (linCap b w) p,
      mainP (bentSys h 0 0 b w γ) (D.G2M (bentSys h 0 0 b w γ)) p.1 p.2 e.1 e.2.1 e.2.2
        + M.movP p e.1 e.2.1 e.2.2 ≤ Lp p)
    (hTB : ∀ t ∈ M.ts, ∀ e ∈ tripleD h (linCap b w) t,
      mainT (bentSys h 0 0 b w γ) (D.fd.G3 (bentSys h 0 0 b w γ)) t.1 t.2.1 t.2.2
          e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2
        + M.movT (bentSys h 0 0 b w γ) t e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2 ≤ Lt t)
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    StepCertF cls26 a v d := by
  obtain ⟨hP, hT, hWP, hWT, hside, hW, -⟩ := Asm.layout26 h 0 0 b w γ
  rw [← hPs] at hP hWP hside hW
  rw [← hTs] at hT hWT hside hW
  refine ⟨h, hstep, _, c, _, _, markedData_ofM
    (sysOf cls26 h (capGen (stepV a v d) (kapA a) (slopeW a (stepV a v d) d)))
    (fun _ hu => hu) D M (linCap b w) Lp Lt c hpos hQ hF (fun δ hδ => by simp [hD] at hδ)
    (fun m hm u hu => hM m hm u (ubox_sub_ufl h hu))
    (fun r s _ _ ha _ ha' _ => capGen_le_linCap hb hw r s ha ha') hP hT hWP hWT hside hW hc hS1
    ⟨fun ρ hρ e he => ?_, fun ρ hρ e he => ?_⟩ hN⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ
    exact hPB p hp e he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hρ
    exact hTB t ht e he

end D4Packing.CasePairs.T2f.Step
