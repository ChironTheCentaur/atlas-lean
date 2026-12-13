/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.InterfaceFreeEnergyUpper

/-!
# Vanishing of 3D cubic Ising critical surface tension from centered-box magnetization decay

## i. Overview

This module instantiates `StatMech.Sharpness.InterfaceFreeEnergyUpper` directly on the
three-dimensional cubic boxes `[-n, n]³` (indexed by `CubeSite n = (Fin (2n + 1))³`) with
horizontal interface cut `z = n ↔ z = n + 1` of exact area `(2n + 1)²`.

Using a collar-plus-interior decomposition of the `(2n + 1)²` seam edges, any uniform interior
magnetization bound `⟨σ_v⟩^+ ≤ g` at distance `≥ r` from the six faces of `[-n, n]³` yields the
explicit finite-volume inequality
```
  (log Z^+_n - log Z^{±}_n) / (2n + 1)² ≤ 2 β (2 g + 8 r / (2n + 1))   (for n ≥ r + 1).
```
Consequently, whenever the centered-box `+` magnetization gap `gap r → 0` as `r → ∞`
(which holds at the 3D critical inverse temperature `β_c(3)` by Aizenman–Duminil-Copin–Sidoravicius
2015), the 3D cubic Dobrushin interface free-energy density vanishes: `τ(β_c(3)) = 0`.
This bypasses the quadratic variance-ordering obstruction (`OddPrismUnequalBridgeVarianceOrder`).

## ii. Key results

- `StatMech.Sharpness.CubicSurfaceTension.card_cutEdges_cubeEdges` : the horizontal seam of
  `[-n, n]³` has exact cardinality `(2n + 1)²` for `n ≥ 1`.
- `StatMech.Sharpness.CubicSurfaceTension.cubic_seam_magnetization_average_le` : collar-plus-
  interior bound `≤ 2 g + 8 r / (2n + 1)` on the average `+` seam magnetization.
- `StatMech.Sharpness.CubicSurfaceTension.cubic_ising_interface_density_le_gap_add_collar` :
  explicit finite-volume upper bound on the 3D Dobrushin interface free-energy density.
- `StatMech.Sharpness.CubicSurfaceTension.cubic_ising_surface_tension_eq_zero_of_gap_tendsto_zero` :
  `gap r → 0` implies the 3D cubic Ising surface tension vanishes (`τ = 0`).

## iii. References

- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge (2017).
-/

@[expose] public section

open Finset Filter Topology
open scoped BigOperators

namespace StatMech
namespace Sharpness
namespace CubicSurfaceTension

open Ising InterfaceFreeEnergyUpper

/-! ## A. Three-dimensional cubic box and horizontal Dobrushin seam -/

/-- Vertices of the 3D cubic box `[-n, n]³`, shifted to `{0, ..., 2n}³`. -/
abbrev CubeSite (n : ℕ) := Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)

/-- Nearest-neighbor adjacency predicate on `CubeSite n`. -/
def cubeAdj (n : ℕ) (u v : CubeSite n) : Bool :=
  decide ((Int.natAbs ((u.1.1 : ℤ) - v.1.1) +
      Int.natAbs ((u.2.1.1 : ℤ) - v.2.1.1) +
      Int.natAbs ((u.2.2.1 : ℤ) - v.2.2.1)) = 1)

/-- Nearest-neighbor edge set of the 3D cubic box `[-n, n]³`. -/
def cubeEdges (n : ℕ) : Finset (Sym2 (CubeSite n)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : CubeSite n × CubeSite n =>
    cubeAdj n p.1 p.2 = true).image fun p => s(p.1, p.2)

lemma cubeEdges_not_isDiag (n : ℕ) : ∀ e ∈ cubeEdges n, ¬ e.IsDiag := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, hp, rfl⟩
  have hadj : cubeAdj n u v = true := (Finset.mem_filter.mp hp).2
  intro hdiag
  rw [Sym2.mk_isDiag_iff] at hdiag
  dsimp only at hdiag
  subst hdiag
  simp [cubeAdj] at hadj

/-- Upper half of `[-n, n]³`: sites with third coordinate `z > n`. -/
def upperHalf (n : ℕ) (v : CubeSite n) : Prop := n < v.2.2.1

instance (n : ℕ) : DecidablePred (upperHalf n) :=
  fun v => inferInstanceAs (Decidable (n < v.2.2.1))

/-- The horizontal seam edge connecting `(x, y, n)` to `(x, y, n + 1)` in `CubeSite n`. -/
def seamEdge {n : ℕ} (hn : 1 ≤ n) (xy : Fin (2 * n + 1) × Fin (2 * n + 1)) :
    Sym2 (CubeSite n) :=
  s((xy.1, xy.2, ⟨n, by omega⟩), (xy.1, xy.2, ⟨n + 1, by omega⟩))

lemma seamEdge_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (seamEdge hn) := by
  intro a b hab
  unfold seamEdge at hab
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, _⟩
  · ext
    · exact congrArg (fun p : CubeSite n => p.1.1) h1
    · exact congrArg (fun p : CubeSite n => p.2.1.1) h1
  · have hz := congrArg (fun p : CubeSite n => p.2.2.1) h1
    dsimp only at hz
    omega

lemma cubeAdj_symm {n : ℕ} {u v : CubeSite n} (h : cubeAdj n u v = true) :
    cubeAdj n v u = true := by
  simp only [cubeAdj, decide_eq_true_eq] at h ⊢
  have h1 : Int.natAbs ((v.1.1 : ℤ) - u.1.1) = Int.natAbs ((u.1.1 : ℤ) - v.1.1) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h2 : Int.natAbs ((v.2.1.1 : ℤ) - u.2.1.1) = Int.natAbs ((u.2.1.1 : ℤ) - v.2.1.1) := by
    rw [← Int.natAbs_neg, neg_sub]
  have h3 : Int.natAbs ((v.2.2.1 : ℤ) - u.2.2.1) = Int.natAbs ((u.2.2.1 : ℤ) - v.2.2.1) := by
    rw [← Int.natAbs_neg, neg_sub]
  omega

/-- Exact characterization of the horizontal Dobrushin cut edges in `[-n, n]³` for `n ≥ 1`. -/
lemma cutEdges_cubeEdges_eq_image {n : ℕ} (hn : 1 ≤ n) :
    cutEdges (cubeEdges n) (upperHalf n) = Finset.univ.image (seamEdge hn) := by
  ext e
  simp only [cutEdges, cubeEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨u, v⟩, hp, rfl⟩, hcut⟩
    have hadj : cubeAdj n u v = true := hp.2
    simp only [cubeAdj, decide_eq_true_eq] at hadj
    simp only [isCutEdge, Sym2.lift_mk, decide_eq_true_eq] at hcut
    simp only [upperHalf] at hcut
    have hcases : (u.2.2.1 ≤ n ∧ n < v.2.2.1) ∨ (v.2.2.1 ≤ n ∧ n < u.2.2.1) := by
      by_cases hu : n < u.2.2.1 <;> by_cases hv : n < v.2.2.1
      · exact absurd (propext (iff_of_true hu hv)) hcut
      · exact Or.inr ⟨by omega, hu⟩
      · exact Or.inl ⟨by omega, hv⟩
      · exact absurd (propext (iff_of_false hu hv)) hcut
    rcases hcases with ⟨huz, hvz⟩ | ⟨hvz, huz⟩
    · have hu_eq : u = (u.1, u.2.1, ⟨n, by omega⟩) := by
        rcases u with ⟨ux, uy, uz⟩
        exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp at *; omega)))
      have hv_eq : v = (u.1, u.2.1, ⟨n + 1, by omega⟩) := by
        rcases u with ⟨ux, uy, uz⟩
        rcases v with ⟨vx, vy, vz⟩
        exact Prod.ext (Fin.ext (by dsimp at *; omega))
          (Prod.ext (Fin.ext (by dsimp at *; omega)) (Fin.ext (by dsimp at *; omega)))
      refine ⟨(u.1, u.2.1), ?_⟩
      unfold seamEdge
      dsimp only
      rw [← hu_eq, ← hv_eq]
    · have hv_eq : v = (v.1, v.2.1, ⟨n, by omega⟩) := by
        rcases v with ⟨vx, vy, vz⟩
        exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp at *; omega)))
      have hu_eq : u = (v.1, v.2.1, ⟨n + 1, by omega⟩) := by
        rcases u with ⟨ux, uy, uz⟩
        rcases v with ⟨vx, vy, vz⟩
        exact Prod.ext (Fin.ext (by dsimp at *; omega))
          (Prod.ext (Fin.ext (by dsimp at *; omega)) (Fin.ext (by dsimp at *; omega)))
      refine ⟨(v.1, v.2.1), ?_⟩
      unfold seamEdge
      dsimp only
      rw [← hv_eq, ← hu_eq, Sym2.eq_swap]
  · rintro ⟨xy, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨((xy.1, xy.2, ⟨n, by omega⟩), (xy.1, xy.2, ⟨n + 1, by omega⟩)), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, cubeAdj, decide_eq_true_eq]
      omega
    · simp only [seamEdge, isCutEdge, Sym2.lift_mk, decide_eq_true_eq]
      simp only [upperHalf]
      intro h
      have hlt : n < n := h ▸ Nat.lt_succ_self n
      exact Nat.lt_irrefl n hlt

/-- The horizontal Dobrushin seam of `[-n, n]³` has exact area `(2n + 1)²` for `n ≥ 1`. -/
theorem card_cutEdges_cubeEdges {n : ℕ} (hn : 1 ≤ n) :
    (cutEdges (cubeEdges n) (upperHalf n)).card = (2 * n + 1) ^ 2 := by
  rw [cutEdges_cubeEdges_eq_image hn, Finset.card_image_of_injective _ (seamEdge_injective hn),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ## B. Collar-plus-interior decomposition and seam magnetization bound -/

/-- A site of `[-n, n]³` at `ℓ^∞`-distance at least `r` from all six boundary faces. -/
def isInteriorSite (n r : ℕ) (v : CubeSite n) : Prop :=
  r ≤ v.1.1 ∧ v.1.1 + r ≤ 2 * n ∧
  r ≤ v.2.1.1 ∧ v.2.1.1 + r ≤ 2 * n ∧
  r ≤ v.2.2.1 ∧ v.2.2.1 + r ≤ 2 * n

/-- A horizontal coordinate `(x, y)` lying in the lateral collar of width `r` around `∂[-n, n]²`. -/
def isCollarXY (n r : ℕ) (xy : Fin (2 * n + 1) × Fin (2 * n + 1)) : Prop :=
  xy.1.1 < r ∨ 2 * n < xy.1.1 + r ∨ xy.2.1 < r ∨ 2 * n < xy.2.1 + r

instance (n r : ℕ) : DecidablePred (isCollarXY n r) :=
  fun xy => inferInstanceAs
    (Decidable (xy.1.1 < r ∨ 2 * n < xy.1.1 + r ∨ xy.2.1 < r ∨ 2 * n < xy.2.1 + r))

private lemma card_fin_lt_le (m r : ℕ) :
    (Finset.univ.filter fun x : Fin m => x.1 < r).card ≤ r := by
  have hinj : Set.InjOn (fun x : Fin m => x.1)
      ((Finset.univ.filter fun x : Fin m => x.1 < r) : Set (Fin m)) :=
    fun _ _ _ _ h => Fin.ext h
  have hsub :
      (Finset.univ.filter fun x : Fin m => x.1 < r).image (fun x : Fin m => x.1) ⊆
        Finset.range r := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc (Finset.univ.filter fun x : Fin m => x.1 < r).card
      = ((Finset.univ.filter fun x : Fin m => x.1 < r).image (fun x : Fin m => x.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range r).card := Finset.card_le_card hsub
    _ = r := Finset.card_range r

private lemma card_fin_upper_le (n r : ℕ) :
    (Finset.univ.filter fun x : Fin (2 * n + 1) => 2 * n < x.1 + r).card ≤ r := by
  let S := Finset.univ.filter fun x : Fin (2 * n + 1) => 2 * n < x.1 + r
  have hinj : Set.InjOn (fun x : Fin (2 * n + 1) => 2 * n - x.1) (S : Set (Fin (2 * n + 1))) := by
    intro x _ y _ hxy
    dsimp only at hxy
    have hx := x.isLt
    have hy := y.isLt
    exact Fin.ext (by omega)
  have hsub : S.image (fun x : Fin (2 * n + 1) => 2 * n - x.1) ⊆ Finset.range r := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    have hx' : 2 * n < x.1 + r := (Finset.mem_filter.mp hx).2
    have hlt := x.isLt
    exact Finset.mem_range.mpr (by omega)
  calc S.card
      = (S.image (fun x : Fin (2 * n + 1) => 2 * n - x.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range r).card := Finset.card_le_card hsub
    _ = r := Finset.card_range r

/-- The lateral collar of width `r` in `{0, ..., 2n}²` contains at most `4 r (2n + 1)` sites. -/
lemma card_collarXY_le (n r : ℕ) :
    (Finset.univ.filter fun xy : Fin (2 * n + 1) × Fin (2 * n + 1) => isCollarXY n r xy).card ≤
      4 * r * (2 * n + 1) := by
  let L₁ := (Finset.univ.filter fun x : Fin (2 * n + 1) => x.1 < r) ×ˢ
    (Finset.univ : Finset (Fin (2 * n + 1)))
  let L₂ := (Finset.univ.filter fun x : Fin (2 * n + 1) => 2 * n < x.1 + r) ×ˢ
    (Finset.univ : Finset (Fin (2 * n + 1)))
  let L₃ := (Finset.univ : Finset (Fin (2 * n + 1))) ×ˢ
    (Finset.univ.filter fun y : Fin (2 * n + 1) => y.1 < r)
  let L₄ := (Finset.univ : Finset (Fin (2 * n + 1))) ×ˢ
    (Finset.univ.filter fun y : Fin (2 * n + 1) => 2 * n < y.1 + r)
  have hsub :
      (Finset.univ.filter fun xy : Fin (2 * n + 1) × Fin (2 * n + 1) => isCollarXY n r xy) ⊆
        (L₁ ∪ L₂) ∪ (L₃ ∪ L₄) := by
    intro xy hxy
    have hc : isCollarXY n r xy := (Finset.mem_filter.mp hxy).2
    rcases hc with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Finset.mem_univ _⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩))
  have h1 : L₁.card ≤ r * (2 * n + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_fin_lt_le (2 * n + 1) r)
  have h2 : L₂.card ≤ r * (2 * n + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_fin_upper_le n r)
  have h3 : L₃.card ≤ r * (2 * n + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ (card_fin_lt_le (2 * n + 1) r)
  have h4 : L₄.card ≤ r * (2 * n + 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ (card_fin_upper_le n r)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu1 := Finset.card_union_le L₁ L₂
  have hu2 := Finset.card_union_le L₃ L₄
  have h4eq : 4 * r * (2 * n + 1) =
      r * (2 * n + 1) + r * (2 * n + 1) + r * (2 * n + 1) + r * (2 * n + 1) := by ring
  omega

/-- Every single-spin Ising expectation is bounded above by `1`. -/
lemma expJ_spin_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (x : V) :
    expJ E J h (fun s => spin s x) ≤ 1 := by
  unfold expJ
  have hZ : 0 < ZJ E J h := ZJ_pos E J h
  rw [div_le_one hZ]
  unfold ZJ
  apply Finset.sum_le_sum
  intro s _
  have hw : 0 ≤ wJ E J h s := (wJ_pos E J h s).le
  have hs : spin s x ≤ 1 := by
    have := abs_spin_le_one s x
    exact (abs_le.mp this).2
  nlinarith

lemma edgeEndpointSpinSum_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (e : Sym2 V) :
    edgeEndpointSpinSum E J h e ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [edgeEndpointSpinSum_mk]
    linarith [expJ_spin_le_one E J h u, expJ_spin_le_one E J h v]

/-- **Collar-plus-interior seam magnetization bound:** if every interior site of `[-n, n]³` at
distance `≥ r` from the boundary has `+` magnetization at most `g ≥ 0`, then for `n ≥ r + 1` the
average endpoint spin sum along the horizontal Dobrushin seam is at most `2 g + 8 r / (2n + 1)`. -/
theorem cubic_seam_magnetization_average_le {n r : ℕ} (hnr : r + 1 ≤ n)
    (β : ℝ) (h : CubeSite n → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (hint : ∀ v : CubeSite n, isInteriorSite n r v →
      expJ (cubeEdges n) (fun _ => β) h (fun s => spin s v) ≤ g) :
    (∑ e ∈ cutEdges (cubeEdges n) (upperHalf n),
        edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h e) /
        ((cutEdges (cubeEdges n) (upperHalf n)).card : ℝ) ≤
      2 * g + (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ) := by
  have hn : 1 ≤ n := by omega
  let L : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  have hLpos : 0 < L := by positivity
  rw [card_cutEdges_cubeEdges hn, cutEdges_cubeEdges_eq_image hn,
    Finset.sum_image (fun a _ b _ hab => seamEdge_injective hn hab)]
  let Collar : Finset (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
    Finset.univ.filter fun xy => isCollarXY n r xy
  let Inner : Finset (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
    Finset.univ.filter fun xy => ¬ isCollarXY n r xy
  have hsplit :
      (∑ xy : Fin (2 * n + 1) × Fin (2 * n + 1),
          edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) =
        (∑ xy ∈ Collar, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) +
        (∑ xy ∈ Inner, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun xy => isCollarXY n r xy)]
  have hcollar_sum :
      (∑ xy ∈ Collar, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) ≤
        8 * (r : ℝ) * L := by
    calc (∑ xy ∈ Collar, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy))
        ≤ ∑ _xy ∈ Collar, (2 : ℝ) :=
          Finset.sum_le_sum fun xy _ => edgeEndpointSpinSum_le_two _ _ _ _
      _ = (Collar.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * r * (2 * n + 1) : ℕ) : ℝ) * 2 := by
          gcongr
          exact_mod_cast card_collarXY_le n r
      _ = 8 * (r : ℝ) * L := by
          dsimp only [L]
          push_cast
          ring
  have hinner_sum :
      (∑ xy ∈ Inner, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) ≤
        2 * g * L ^ 2 := by
    have hpt : ∀ xy ∈ Inner,
        edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy) ≤ 2 * g := by
      intro xy hxy
      have hnot : ¬ isCollarXY n r xy := (Finset.mem_filter.mp hxy).2
      simp only [isCollarXY, not_or, not_lt] at hnot
      rcases hnot with ⟨hx1, hx2, hy1, hy2⟩
      have hlow : isInteriorSite n r (xy.1, xy.2, ⟨n, by omega⟩) :=
        ⟨hx1, hx2, hy1, hy2, by dsimp; omega, by dsimp; omega⟩
      have hhi : isInteriorSite n r (xy.1, xy.2, ⟨n + 1, by omega⟩) :=
        ⟨hx1, hx2, hy1, hy2, by dsimp; omega, by dsimp; omega⟩
      unfold seamEdge
      rw [edgeEndpointSpinSum_mk]
      linarith [hint _ hlow, hint _ hhi]
    have hcard_le : (Inner.card : ℝ) ≤ L ^ 2 := by
      have hnat : Inner.card ≤ (2 * n + 1) ^ 2 := by
        calc Inner.card ≤ (Finset.univ : Finset (Fin (2 * n + 1) × Fin (2 * n + 1))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (2 * n + 1) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      dsimp only [L]
      exact_mod_cast hnat
    calc (∑ xy ∈ Inner, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy))
        ≤ ∑ _xy ∈ Inner, (2 * g) := Finset.sum_le_sum hpt
      _ = (Inner.card : ℝ) * (2 * g) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L ^ 2 * (2 * g) := mul_le_mul_of_nonneg_right hcard_le (by linarith)
      _ = 2 * g * L ^ 2 := by ring
  have hcast : (((2 * n + 1) ^ 2 : ℕ) : ℝ) = L ^ 2 := by
    dsimp only [L]; push_cast; ring
  rw [hsplit, hcast]
  have hnum :
      (∑ xy ∈ Collar, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) +
        (∑ xy ∈ Inner, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) ≤
        2 * g * L ^ 2 + 8 * (r : ℝ) * L := by
    linarith
  calc ((∑ xy ∈ Collar, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy)) +
        (∑ xy ∈ Inner, edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h (seamEdge hn xy))) / L ^ 2
      ≤ (2 * g * L ^ 2 + 8 * (r : ℝ) * L) / L ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg L)
    _ = 2 * g + (8 * (r : ℝ)) / L := by
        field_simp [hLpos.ne']

/-! ## C. 3D cubic Dobrushin interface free-energy bound and critical surface tension vanishing -/

/-- **Explicit finite-volume upper bound on 3D cubic Ising interface free-energy density:**
on `[-n, n]³` (`n ≥ r + 1`), if every site at distance `≥ r` from `∂[-n, n]³` has `+` magnetization
at most `g ≥ 0`, then the Dobrushin interface free-energy density satisfies
`(log Z^+_n - log Z^{±}_n) / (2n + 1)² ≤ 2 β (2 g + 8 r / (2n + 1))`. -/
theorem cubic_ising_interface_density_le_gap_add_collar {n r : ℕ} (hnr : r + 1 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) (h : CubeSite n → ℝ) (hh : ∀ v, 0 ≤ h v)
    (g : ℝ) (hg : 0 ≤ g)
    (hint : ∀ v : CubeSite n, isInteriorSite n r v →
      expJ (cubeEdges n) (fun _ => β) h (fun s => spin s v) ≤ g) :
    (Real.log (ZJ (cubeEdges n) (fun _ => β) h) -
        Real.log (ZJ (cubeEdges n) (fun _ => β) (dobrushinField (upperHalf n) h))) /
        (((2 * n + 1) ^ 2 : ℕ) : ℝ) ≤
      2 * β * (2 * g + (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hcard : (cutEdges (cubeEdges n) (upperHalf n)).card = (2 * n + 1) ^ 2 :=
    card_cutEdges_cubeEdges hn
  have hbase := ising_dobrushin_interface_free_energy_le_linear_magnetization
    (cubeEdges n) (cubeEdges_not_isDiag n) (upperHalf n) hβ h hh
  have hdiv := div_le_div_of_nonneg_right hbase
    (Nat.cast_nonneg ((cutEdges (cubeEdges n) (upperHalf n)).card))
  rw [mul_div_assoc] at hdiv
  have havg := cubic_seam_magnetization_average_le hnr β h g hg hint
  have hstep :
      2 * β *
          ((∑ e ∈ cutEdges (cubeEdges n) (upperHalf n),
              edgeEndpointSpinSum (cubeEdges n) (fun _ => β) h e) /
            ((cutEdges (cubeEdges n) (upperHalf n)).card : ℝ)) ≤
        2 * β * (2 * g + (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left havg (by linarith)
  rw [← hcard]
  exact hdiv.trans hstep

/-- **3D Cubic Critical Surface Tension Vanishing Theorem:** if the centered-box `+` magnetization
gap `gap r → 0` as `r → ∞` (which holds at `β_c(3)` by ADCS 2015) and uniformly bounds interior
sites of `[-n, n]³` under `+` boundary field `h n ≥ 0`, then any nonnegative thermodynamic limit
`τ` of the 3D cubic Dobrushin interface free-energy density vanishes: `τ = 0`. -/
theorem cubic_ising_surface_tension_eq_zero_of_gap_tendsto_zero
    {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ n, CubeSite n → ℝ) (hh : ∀ n v, 0 ≤ h n v)
    (gap : ℕ → ℝ) (hgap_nonneg : ∀ r, 0 ≤ gap r)
    (hgap_zero : Tendsto gap atTop (nhds 0))
    (hint : ∀ n r (v : CubeSite n), isInteriorSite n r v →
      expJ (cubeEdges n) (fun _ => β) (h n) (fun s => spin s v) ≤ gap r)
    (τ : ℝ) (hτ_nonneg : 0 ≤ τ)
    (hlim : Tendsto (fun n =>
        (Real.log (ZJ (cubeEdges n) (fun _ => β) (h n)) -
          Real.log (ZJ (cubeEdges n) (fun _ => β) (dobrushinField (upperHalf n) (h n)))) /
          (((2 * n + 1) ^ 2 : ℕ) : ℝ)) atTop (nhds τ)) :
    τ = 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → τ ≤ ε := by
    intro ε hε
    rcases hβ.eq_or_lt with rfl | hβpos
    · have hzero : ∀ᶠ n in atTop,
          (Real.log (ZJ (cubeEdges n) (fun _ => (0 : ℝ)) (h n)) -
            Real.log (ZJ (cubeEdges n) (fun _ => (0 : ℝ)) (dobrushinField (upperHalf n) (h n)))) /
            (((2 * n + 1) ^ 2 : ℕ) : ℝ) ≤ 0 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hb := cubic_ising_interface_density_le_gap_add_collar (n := n) (r := 0) (by omega)
          le_rfl (h n) (hh n) (gap 0) (hgap_nonneg 0) (hint n 0)
        simpa using hb
      have hτ0 : τ ≤ 0 := le_of_tendsto hlim hzero
      linarith
    · have hgap_ev : ∀ᶠ r in atTop, gap r < ε / (8 * β) :=
        hgap_zero.eventually (eventually_lt_nhds (by positivity))
      obtain ⟨r, hr⟩ := hgap_ev.exists
      have hbound_ev : ∀ᶠ n in atTop,
          (Real.log (ZJ (cubeEdges n) (fun _ => β) (h n)) -
            Real.log (ZJ (cubeEdges n) (fun _ => β) (dobrushinField (upperHalf n) (h n)))) /
            (((2 * n + 1) ^ 2 : ℕ) : ℝ) ≤
          2 * β * (2 * gap r + (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)) := by
        filter_upwards [eventually_ge_atTop (r + 1)] with n hn
        exact cubic_ising_interface_density_le_gap_add_collar hn hβ (h n) (hh n)
          (gap r) (hgap_nonneg r) (hint n r)
      have hdenom : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop := by
        refine Filter.tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop
        exact_mod_cast (by omega : n ≤ 2 * n + 1)
      have hcollar_lim :
          Tendsto (fun n : ℕ => (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hdenom
      have hrhs_lim :
          Tendsto (fun n : ℕ =>
            2 * β * (2 * gap r + (8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)))
            atTop (nhds (4 * β * gap r)) := by
        have h1 := (tendsto_const_nhds (x := 2 * gap r)).add hcollar_lim
        have h2 := h1.const_mul (2 * β)
        convert h2 using 2
        ring
      have hτ_le : τ ≤ 4 * β * gap r :=
        le_of_tendsto_of_tendsto hlim hrhs_lim hbound_ev
      have h4β : 4 * β * gap r < ε / 2 := by
        have hpos4 : (0 : ℝ) < 4 * β := by positivity
        have hmul := mul_lt_mul_of_pos_left hr hpos4
        have hsimp : 4 * β * (ε / (8 * β)) = ε / 2 := by
          field_simp [hβpos.ne']
          ring
        linarith
      linarith
  have hτ_le_zero : τ ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    simpa using hle_eps ε hε
  exact le_antisymm hτ_le_zero hτ_nonneg

end CubicSurfaceTension
end Sharpness
end StatMech
