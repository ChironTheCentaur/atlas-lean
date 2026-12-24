/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.PairCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUV2Cap

/-!
# c2624 bent slices: pair pieces from the two-cap `u v` charts (BB7-T2f G4c)

For the ten slices `2.30 … 2.445` the cap of a pair type `(r, s)` is bent (`γ_rs > 0`): `capParts`
cuts the marks along `t = w_rs a + w_sr b = t_rs` into the part `t ≤ t_rs` with the cap
`cap₁ = b_rs + t` and the part `t ≥ t_rs` with `cap₂ = b_rs + γ t_rs + (1 − γ) t`. A single
affine cap over the whole box does not bound these rows (the deposit's checker rejects each cap
alone on the shifted box), but with `γ ≥ 0` each part's cap is the smaller of the two there, so
both parts lie
in `{y ≤ min (cap₁, cap₂)}` over the box, which `PairChartsUV2K` bounds
(`MarkedBound/Bridge/ChartsUV2Cap.lean`).

`bentPairPieces_of_chartsUV2`: every part of `capParts` (with the rows `dom` of a floors' branch
that keep the marks in a box `[lo₁, h₁] × [lo₂, h₂]`) is a `PairPiece`, from the bound `BoundUV2` of
the row shifted to the box's corner under the two shifted caps. This is the `hP` of
`bentPairBound_of_pieces`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.BentCh

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts D4Packing.Marked
open D4Packing.CasePairs.T2f.PairCh D4Packing.CasePairs.T2f D4Packing.Cases

theorem sl_val (wr ws : ℝ) (u : Fin 2 → ℝ) :
    ∑ a, (eV (0 : Fin 2) wr a + eV (1 : Fin 2) ws a) * u a = wr * u 0 + ws * u 1 := by
  simp only [Finset.sum_add_distrib, add_mul, sum_eV]

/-- **The bent pair pieces from the two-cap charts.** If the rows `dom` keep the marks in
`[lo₁, h₁] × [lo₂, h₂]`, `γ_rs ≥ 0`, the ceiling `κ` is above the first shifted cap on the
shifted box, and the shifted row is bounded (`BoundUV2`, from `PairChartsUV2K` by
`boundUV2_of_charts`, possibly on coarser parameters by `BoundUV2.mono`) under the shifted caps
`cap₁ = b + t`, `cap₂ = b + γ t_rs + (1 − γ) t`, then every part of `capParts` is a `PairPiece`. -/
theorem bentPairPieces_of_chartsUV2 (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2)
    (hγ : 0 ≤ γ r s) (dom : List (Row 2)) (L : ℝ) (R : ℝ → ℝ → ℝ → ℝ) (lo1 h1 lo2 h2 κ : ℝ)
    (hbox : ∀ u : Fin 2 → ℝ, (∀ ρ ∈ dom, ρ.ok u) →
      lo1 ≤ u 0 ∧ u 0 ≤ h1 ∧ lo2 ≤ u 1 ∧ u 1 ≤ h2)
    (hκ : ∀ a b', 0 ≤ a → a ≤ h1 - lo1 → 0 ≤ b' → b' ≤ h2 - lo2 →
      b r s + w r s * lo1 + w s r * lo2 + w r s * a + w s r * b' ≤ κ)
    (hC : BoundUV2 (h1 - lo1) (h2 - lo2) (b r s + w r s * lo1 + w s r * lo2) (w r s)
      (w s r) (b r s + γ r s * tb h w r s + (1 - γ r s) * (w r s * lo1 + w s r * lo2))
      ((1 - γ r s) * w r s) ((1 - γ r s) * w s r) κ L (shiftP lo1 lo2 R)) :
    ∀ p ∈ capParts h b w γ r s (0 : Fin 2) 1, PairPiece (dom ++ p.1) p.2 L R := by
  intro p hp y u hu hy0 hy1
  obtain ⟨h0a, h1a, h0b, h1b⟩ := hbox u fun ρ hρ => hu ρ (List.mem_append_left _ hρ)
  -- below both (unshifted) caps
  set t := w r s * u 0 + w s r * u 1 with ht
  have both : y ≤ b r s + t ∧ y ≤ b r s + γ r s * tb h w r s + (1 - γ r s) * t := by
    unfold capParts at hp
    split_ifs at hp with hg
    · simp only [List.mem_singleton] at hp; subst hp
      rw [cap_val2] at hy1
      simp only [eV, Fin.isValue, ite_true, Fin.reduceEq, ite_false, add_zero, zero_add] at hy1
      rw [hg]; constructor <;> linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have hrow := hu _ (List.mem_append_right _ (List.mem_singleton_self _))
        simp only [Row.ok, sl_val] at hrow
        rw [cap_val2] at hy1
        simp only [eV, Fin.isValue, ite_true, Fin.reduceEq, ite_false, add_zero, zero_add] at hy1
        refine ⟨by linarith, ?_⟩
        nlinarith
      · have hrow := hu _ (List.mem_append_right _ (List.mem_singleton_self _))
        simp only [Row.ok] at hrow
        have e : ∑ a, -(eV (0 : Fin 2) (w r s) a + eV (1 : Fin 2) (w s r) a) * u a = -t := by
          rw [ht, ← sl_val, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [e] at hrow
        rw [cap_val2] at hy1
        simp only [eV, Fin.isValue, ite_true, Fin.reduceEq, ite_false, add_zero, zero_add] at hy1
        refine ⟨?_, by linarith⟩
        nlinarith
  have key := hC y (u 0 - lo1) (u 1 - lo2) (by linarith) (by linarith) (by linarith)
    (by linarith) hy0 (by linarith [both.1]) (by linarith [both.2])
    (le_trans (by linarith [both.1]) (hκ (u 0 - lo1) (u 1 - lo2) (by linarith) (by linarith)
      (by linarith) (by linarith)))
  simpa [shiftP] using key

/-- The ceiling of `bentPairPieces_of_chartsUV2` for nonnegative slopes: the first cap at the far
corner of the box. -/
theorem capCeil_of_nonneg (c w1 w2 H1 H2 κ : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hκ : c + w1 * H1 + w2 * H2 ≤ κ) :
    ∀ a b', 0 ≤ a → a ≤ H1 → 0 ≤ b' → b' ≤ H2 → c + w1 * a + w2 * b' ≤ κ := by
  intro a b' _ ha _ hb
  nlinarith

end D4Packing.CasePairs.T2f.BentCh
