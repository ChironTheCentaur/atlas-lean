/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentTie
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Counts

/-!
# The count rows of the slices 2.430-2.445 tied to their two-cap charts (BB7-T2f G4c, rungs A-B)

The row `(0, 1)` of the slices with a count field (`lat`, G3e `Counts.lean`) is the pair row plus
`Σ_k c_k(b)(2 J̄_k − 48 J_k(y, a))` (`countsRow`; the counts' `K = 2 J̄`, `N = 48` of the slices'
`addCountsP 0 1 (2 ·) 48`). With the deposit's uncut `J = Jlin` the count part is constant in
the cosine `y` between consecutive thresholds `q'` and bilinear in the marks there, so the chart
generator (`gen_bent_json.py --counts`) cuts the cosine into closed pieces `[lo, hi]` and writes each
piece in the cosine `y − (lo + 1)` (its floor at `−1`). This file:

* `QPoly.tshift`, `ev_tshift`: a coefficient list shifted in its variable (`p(y + s)`, Horner);
* `shiftY_R`: under `ListsOK` of the lists shifted in the marks and then in the cosine, the row at
  `(y, l₁ + a, l₂ + b)` is the integer row at `(y − s, a, b)`;
* `boundUV2_of_ypieces`: a `BoundUV2` from one `BoundUV2` per cosine piece;
* `countsRow`, `countsRow_mono`: the count row, and the cut `J` (`Jc`, `Jb`) below the uncut one
  (`Jlin`; `Jb q = Jlin q 0`) where every `c_k(b) ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.BentCounts

open Finset D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.Marked
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2f D4Packing.CasePairs.T2f.PairCh
open D4Packing.CasePairs.T2f.PairRowM D4Packing.CasePairs.T2f.BentTie D4Packing.CasePairs.T2f.Counts
open D4Packing.MarkedExplicit

/-! ### Shifting the cosine -/

/-- `p(y + s)` as a coefficient list (Horner: `c + (y + s) q(y + s)`). -/
def tshift (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => QPoly.add [c] (QPoly.add (QPoly.smul s (tshift s p)) (0 :: tshift s p))

theorem ev_tshift (s : ℚ) (p : List ℚ) (y : ℝ) : QPoly.ev (tshift s p) y = QPoly.ev p (y + s) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [tshift, QPoly.ev_add, QPoly.ev_smul, QPoly.ev_cons, QPoly.ev_nil, ih,
      Rat.cast_zero]
    ring

/-- **A row shifted in the marks and in the cosine is the integer row `r`.** -/
theorem shiftY_R {Q : ℕ} {A B1 B2 W : List ℚ} {r : UVK.UVRow} (l1 l2 s : ℚ)
    (h : ListsOK Q (tshift s (shA A B1 B2 W l1 l2)) (tshift s (shB1 B1 W l2))
      (tshift s (shB2 B2 W l1)) (tshift s W) r) (y a b : ℝ) :
    QPoly.ev A y + ((l1 : ℝ) + a) * QPoly.ev B1 y + ((l2 : ℝ) + b) * QPoly.ev B2 y
      + ((l1 : ℝ) + a) * ((l2 : ℝ) + b) * QPoly.ev W y = r.R (y - s) a b := by
  rw [R_eq_of h]
  simp only [ev_tshift, sub_add_cancel, shA, shB1, shB2, QPoly.ev_add, QPoly.ev_smul]
  push_cast
  ring

/-! ### A bound from cosine pieces -/

/-- **`BoundUV2` from pieces of the cosine.** Each piece `(lo, hi, Rp)` is bounded in the cosine
`y − (lo + 1)` (floor `−1` there, caps lowered by `lo + 1`, ceiling `hi − (lo + 1)`), and every
admissible cosine lies in a piece on which the row is `Rp` shifted. -/
theorem boundUV2_of_ypieces {h1 h2 c0 w1 w2 c0' w1' w2' κ L : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (ps : List (ℝ × ℝ × (ℝ → ℝ → ℝ → ℝ)))
    (hB : ∀ p ∈ ps, BoundUV2 h1 h2 (c0 - (p.1 + 1)) w1 w2 (c0' - (p.1 + 1)) w1' w2'
      (p.2.1 - (p.1 + 1)) L p.2.2)
    (hcov : ∀ y, -1 ≤ y → y ≤ κ → ∃ p ∈ ps, p.1 ≤ y ∧ y ≤ p.2.1 ∧
      ∀ a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → R y a b = p.2.2 (y - (p.1 + 1)) a b) :
    BoundUV2 h1 h2 c0 w1 w2 c0' w1' w2' κ L R := by
  intro y a b ha0 ha1 hb0 hb1 hy0 hy1 hy2 hyk
  obtain ⟨p, hp, hlo, hhi, he⟩ := hcov y hy0 hyk
  rw [he a b ha0 ha1 hb0 hb1]
  exact hB p hp _ a b ha0 ha1 hb0 hb1 (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### The count row -/

/-- The row `R` plus the counts of `L` (`K = 2 J̄`, `N = 48`). -/
noncomputable def countsRow (L : List CountSpec) (R : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun y a b => R y a b + (L.map fun k => k.c b * (2 * k.Jbar - 48 * k.J y a)).sum

theorem Jb_eq_Jlin (q x u : ℝ) : Jb q x u = Jlin q 0 x u := by
  unfold Jb Jlin; split_ifs <;> simp

/-- A cut count is below the uncut one where its coefficient is nonnegative. -/
def CutBelow (k k' : CountSpec) : Prop :=
  k.c = k'.c ∧ k.Jbar = k'.Jbar ∧ ∀ y a, k'.J y a ≤ k.J y a

theorem cutBelow_Jc (q v : ℝ) (J : ℝ) (c : ℝ → ℝ) :
    CutBelow ⟨J, c, Jc q v⟩ ⟨J, c, Jlin q v⟩ :=
  ⟨rfl, rfl, fun y a => Jlin_le_Jc q v y a⟩

theorem cutBelow_Jb (q : ℝ) (J : ℝ) (c : ℝ → ℝ) :
    CutBelow ⟨J, c, Jb q⟩ ⟨J, c, Jlin q 0⟩ :=
  ⟨rfl, rfl, fun y a => (Jb_eq_Jlin q y a).ge⟩

/-- **The count row with cut `J`s is at most the one with uncut `J`s**, where every coefficient
`c_k(b)` is nonnegative. -/
theorem countsRow_mono {L L' : List CountSpec} (hL : List.Forall₂ CutBelow L L')
    (R : ℝ → ℝ → ℝ → ℝ) (y a b : ℝ) (hc : ∀ k ∈ L, 0 ≤ k.c b) :
    countsRow L R y a b ≤ countsRow L' R y a b := by
  unfold countsRow
  suffices h : (L.map fun k => k.c b * (2 * k.Jbar - 48 * k.J y a)).sum ≤
      (L'.map fun k => k.c b * (2 * k.Jbar - 48 * k.J y a)).sum by linarith
  induction hL with
  | nil => simp
  | @cons k k' L L' hk _ ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨e1, e2, hJ⟩ := hk
    have h0 : 0 ≤ k.c b := hc k List.mem_cons_self
    have := ih (fun k'' hk'' => hc k'' (List.mem_cons_of_mem k hk''))
    rw [← e1, ← e2]
    nlinarith [mul_le_mul_of_nonneg_left (hJ y a) h0]

/-- An affine coefficient nonnegative at both ends of `[0, h]` is nonnegative on it. -/
theorem aff_nonneg (α β h b : ℝ) (h0 : 0 ≤ α) (h1 : 0 ≤ α + β * h) (hb0 : 0 ≤ b) (hb1 : b ≤ h) :
    0 ≤ α + β * b := by
  rcases le_total 0 β with hβ | hβ
  · nlinarith
  · nlinarith

/-- **The count row, shifted to a branch corner and in the cosine, is the integer row `r`**: the
row `R` has the lists `A, B₁, B₂, W`, the counts of `L` are `κ₀ + κ₁ a + κ₂ b + κ₃ a b` at the
point, and the lists with `[κ.]` added, shifted, are `ListsOK` against `r`. -/
theorem countsRow_shift_R {Q : ℕ} {A B1 B2 W : List ℚ} {r : UVK.UVRow} {R : ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ y a b, R y a b = QPoly.ev A y + a * QPoly.ev B1 y + b * QPoly.ev B2 y
      + a * b * QPoly.ev W y)
    (L : List CountSpec) (k0 k1 k2 k3 l1 l2 s : ℚ)
    (h : ListsOK Q
      (tshift s (shA (QPoly.add A [k0]) (QPoly.add B1 [k1]) (QPoly.add B2 [k2]) (QPoly.add W [k3]) l1 l2))
      (tshift s (shB1 (QPoly.add B1 [k1]) (QPoly.add W [k3]) l2))
      (tshift s (shB2 (QPoly.add B2 [k2]) (QPoly.add W [k3]) l1)) (tshift s (QPoly.add W [k3])) r)
    (y a b : ℝ)
    (hc : (L.map fun k => k.c ((l2 : ℝ) + b) * (2 * k.Jbar - 48 * k.J y ((l1 : ℝ) + a))).sum =
      k0 + k1 * ((l1 : ℝ) + a) + k2 * ((l2 : ℝ) + b) + k3 * ((l1 : ℝ) + a) * ((l2 : ℝ) + b)) :
    shiftP l1 l2 (countsRow L R) y a b = r.R (y - s) a b := by
  rw [← shiftY_R l1 l2 s h y a b]
  simp only [shiftP, countsRow, hR, hc, QPoly.ev_add, QPoly.ev_cons, QPoly.ev_nil]
  ring

/-- `countsRow_shift_R` with the shifts written as real numbers. -/
theorem countsRow_shift_R' {Q : ℕ} {A B1 B2 W : List ℚ} {r : UVK.UVRow} {R : ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ y a b, R y a b = QPoly.ev A y + a * QPoly.ev B1 y + b * QPoly.ev B2 y
      + a * b * QPoly.ev W y)
    (L : List CountSpec) (k0 k1 k2 k3 l1 l2 s : ℚ)
    (h : ListsOK Q
      (tshift s (shA (QPoly.add A [k0]) (QPoly.add B1 [k1]) (QPoly.add B2 [k2]) (QPoly.add W [k3]) l1 l2))
      (tshift s (shB1 (QPoly.add B1 [k1]) (QPoly.add W [k3]) l2))
      (tshift s (shB2 (QPoly.add B2 [k2]) (QPoly.add W [k3]) l1)) (tshift s (QPoly.add W [k3])) r)
    {l1' l2' s' : ℝ} (e1 : (l1 : ℝ) = l1') (e2 : (l2 : ℝ) = l2') (e3 : (s : ℝ) = s') (y a b : ℝ)
    (hc : (L.map fun k => k.c ((l2 : ℝ) + b) * (2 * k.Jbar - 48 * k.J y ((l1 : ℝ) + a))).sum =
      k0 + k1 * ((l1 : ℝ) + a) + k2 * ((l2 : ℝ) + b) + k3 * ((l1 : ℝ) + a) * ((l2 : ℝ) + b)) :
    shiftP l1' l2' (countsRow L R) y a b = r.R (y - s') a b := by
  subst e1 e2 e3
  exact countsRow_shift_R hR L k0 k1 k2 k3 l1 l2 s h y a b hc

/-! ### The count rows of G3e's list -/

theorem countsRow_nil (R : ℝ → ℝ → ℝ → ℝ) : countsRow [] R = R := by
  funext y a b; simp [countsRow]

theorem countsRow_cons (k : CountSpec) (L : List CountSpec) (R : ℝ → ℝ → ℝ → ℝ) :
    countsRow (k :: L) R = countsRow L (fun y a b => R y a b + k.c b * (2 * k.Jbar - 48 * k.J y a)) := by
  funext y a b; simp only [countsRow, List.map_cons, List.sum_cons]; ring

/-- **Every row of G3e's `addCountsP` (`K = 2 J̄`, `N = 48`) is a row of `P`, with `countsRow L`
in place of its row where its type is `(s, p)`.** -/
theorem mem_addCountsP {C : Type} [DecidableEq C] (s p : C) (L : List CountSpec) :
    ∀ (P : List (PairRow C)), ∀ ρ ∈ addCountsP s p (fun J => 2 * J) 48 P L, ∃ ρ0 ∈ P,
      ((ρ0.r = s ∧ ρ0.s = p) → ρ = ⟨ρ0.r, ρ0.s, countsRow L ρ0.R, ρ0.D, ρ0.L⟩) ∧
      (¬ (ρ0.r = s ∧ ρ0.s = p) → ρ = ρ0) := by
  induction L with
  | nil =>
    intro P ρ hρ
    refine ⟨ρ, hρ, fun _ => ?_, fun _ => rfl⟩
    rw [countsRow_nil]
  | cons k L ih =>
    intro P ρ hρ
    obtain ⟨ρ1, h1, hA, hB⟩ := ih _ ρ hρ
    obtain ⟨ρ0, h0, rfl⟩ := List.mem_map.1 h1
    refine ⟨ρ0, h0, fun ht => ?_, fun ht => ?_⟩
    · rw [if_pos ht] at hA
      rw [hA ht, countsRow_cons]
      rfl
    · rw [if_neg ht] at hB
      exact hB ht

/-- The marks of a point of `bentPairD` are in the box. -/
theorem bentPairD_box {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ} {r s : Fin 2}
    {d : ℝ × ℝ × ℝ} (hd : d ∈ bentPairD h ℓ0 ℓ b w γ r s) :
    (0 ≤ d.2.1 ∧ d.2.1 ≤ h r) ∧ (0 ≤ d.2.2 ∧ d.2.2 ≤ h s) := by
  obtain ⟨⟨ha, hb, -⟩, -⟩ := hd
  exact ⟨ha, hb⟩

end D4Packing.CasePairs.T2f.BentCounts
