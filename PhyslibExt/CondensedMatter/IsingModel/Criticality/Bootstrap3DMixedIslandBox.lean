/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DIsingIslandCapstone

/-!
# The 3D Ising Closed Island from a Finite Rectangle Cover

`Bootstrap3DIsingIslandCapstone` states the closed island as the named Prop
`MixedIslandEnclosure Sys sLo sHi eLo eHi`: every `(Δ_σ, Δ_ε)` at which a mixed truncation `Sys`
has a solution lies in the open box `(sLo, sHi) × (eLo, eHi)`. This module reduces that Prop to
finitely many **rectangle exclusions**, each of the kind a dual functional can certify, and lifts
the one-variable Bernstein positivity of `Bootstrap3DHighOrderB4Uniform` (PR #32) to two
variables `(Δ_σ, Δ_ε)`.

## Contents

1. **Section A (`Bern2`): two-variable Bernstein positivity.** `bern n i t` is the Bernstein basis
   polynomial. For a coefficient array `c : Fin (m + 1) → Fin (n + 1) → ℝ` the tensor form
   `bern2 m n c u v` is at least `δ` on `[0, 1]²` once every coefficient is at least `δ`
   (`bern2_ge`), because the products of the two bases are nonnegative and sum to `1`.
2. **Section B (`IslandRect`): rectangles.** `IslandRect` is a closed rectangle in the
   `(Δ_σ, Δ_ε)` plane. `IslandRect.ge_of_bern2` is the rectangle version of #32's strip
   certificate: if `f` pulled back to `[0, 1]²` is a Bernstein form with all coefficients `≥ δ`,
   then `f ≥ δ` on the rectangle; `IslandRect.family_nonneg_of_bern2` is the same with `δ = 0`
   and coefficients depending on a further parameter (a Casimir or dimension variable), which is
   how #32 handles the operator families. `RectExcludes Sys R` says no point of `R` solves `Sys`,
   and `mixedRectExcludes` produces it for the `Λ = 3` mixed system from one functional with the
   hypotheses of `MixedCorrelator3DSolution.exclusion` holding on the whole rectangle.
3. **Section C (`IslandCover`): cover to enclosure.** `SlabGrid a b c d` is a grid of rectangles
   over the slab `[a, b] × [c, d]`; it covers the slab (`SlabGrid.cover`, no monotonicity of the
   breakpoints needed). The complement of the open box inside a frame `[S0, S1] × [E0, E1]` is
   the union of four slabs, so **a frame plus four excluded slabs is equivalent to
   `MixedIslandEnclosure`** (`mixedIslandEnclosure_of_slabs`, `slabs_of_mixedIslandEnclosure`), and
   a grid whose every cell is excluded excludes its slab (`SlabGrid.excluded`).
4. **Section D (`IsingIslandBox`): the target box.** For the target box
   `[517/1000, 5195/10000] × [7/5, 57/40]` and the system `isingIslandSys Mix` (a CFT as in
   `IsingIslandData` with `Δ_σ` in #32's strip `[1/2, 5184/10000]` that also solves the mixed
   truncation `Mix`), the frame `[1/2, 5184/10000] × [1/2, 73/50]` is **proved** from
   `IsingIslandData.strip_bounds`, and the right slab is empty because `5184/10000 < 5195/10000`.
   So `MixedIslandEnclosure` for the box follows from three slab exclusions
   (`isingIslandBox_enclosure`), or from three grids with every cell excluded
   (`isingIslandBox_enclosure_of_grids`), and `isingIslandBox_capstone` turns that into
   `17/500 < η < 39/1000`, `5/8 < ν < 40/63` and the spin-2 window `307/100`.
5. **Section E (`IslandBernsteinExample`): the 2D Bernstein step on a real functional.** The
   identity term of the P9 certificate `mixedCert1Alpha` is a polynomial of bidegree `(3, 3)` in
   `(Δ_σ, Δ_ε)`. Its sixteen Bernstein coefficients on
   `[51/100, 5184/10000] × [9/10, 1]` are exact rationals, all `≥ 3/20`, so the identity term is
   `≥ 3/20` on the whole rectangle (`mixedCert1Alpha_identity_rect`). It is negative at
   `(1/2, 1)` (`mixedCert1Alpha_identity_neg_corner`), so the rectangle cannot be widened to
   `Δ_σ = 1/2` and the certificate is not vacuous.

## What is not here

The rectangle exclusions themselves. The `Λ = 3` and `Λ = 5` mixed systems are not expected to
close an island (see `Bootstrap3DIsingIslandCapstone`); the literature island needs higher
derivative order. The functionals and blocks for that are packets P46-B and P46-C. This module
fixes the target those certificates must meet: three slab Props, each a finite list of rectangle
exclusions, with nothing else between them and `MixedIslandEnclosure`.

## Comparison

| quantity | source | value | status |
|---|---|---|---|
| `Δ_σ` window | strip of PR #32 | `[1/2, 5184/10000]` | in `isingIslandSys` |
| `Δ_ε` window | `IsingIslandData.strip_bounds` | `(1/2, 73/50)` | Lean |
| target box `Δ_σ` | packet P46-A | `[517/1000, 5195/10000]` | target |
| target box `Δ_ε` | packet P46-A | `[7/5, 57/40]` | target |
| `η` from the box | `isingIslandBox_capstone` | `(17/500, 39/1000)` | Lean, given 3 slab Props |
| `ν` from the box | `isingIslandBox_capstone` | `(5/8, 40/63)` | Lean, given 3 slab Props |
| `η` | numerical `Δ_σ = 0.5181489(10)` | `≈ 0.03630` | float |
| `ν` | numerical `Δ_ε = 1.412625` | `≈ 0.62997` | float |

The float rows are quoted from `Bootstrap3DIsingIslandCapstone` and are not used in any proof.

## Scope note

As in every source module, all statements are conditional on the crossing-solution structures
they take. Nothing here derives conformal invariance or the scaling limit of the lattice `ℤ³`
Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

universe u v

/-! ## A. Two-variable Bernstein positivity -/

section Bern2

/-- The Bernstein basis polynomial `C(n, i) t^i (1 - t)^(n - i)`. -/
def bern (n i : ℕ) (t : ℝ) : ℝ := (n.choose i : ℝ) * t ^ i * (1 - t) ^ (n - i)

theorem bern_nonneg {n i : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bern n i t := by
  have : 0 ≤ 1 - t := by linarith
  unfold bern
  positivity

/-- The Bernstein basis is a partition of unity. -/
theorem sum_bern (n : ℕ) (t : ℝ) : ∑ i : Fin (n + 1), bern n i t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bern n i t)]
  have h := (add_pow t (1 - t) n).symm
  rw [show t + (1 - t) = 1 by ring, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bern
  ring

/-- The tensor Bernstein form of bidegree `(m, n)` with coefficients `c`. -/
def bern2 (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℝ) (u v : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), c i j * (bern m i u * bern n j v)

/-- **Two-variable Bernstein bound.** If every coefficient is at least `δ`, the form is at least
`δ` on `[0, 1]²`. -/
theorem bern2_ge {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ} {δ u v : ℝ}
    (hc : ∀ i j, δ ≤ c i j) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    δ ≤ bern2 m n c u v := by
  have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), bern m i u * bern n j v = 1 := by
    rw [← Finset.sum_mul_sum, sum_bern, sum_bern, one_mul]
  calc δ = δ * ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), bern m i u * bern n j v := by
        rw [hsum, mul_one]
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), δ * (bern m i u * bern n j v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ bern2 m n c u v := by
        unfold bern2
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hc i j)
          (mul_nonneg (bern_nonneg hu0 hu1) (bern_nonneg hv0 hv1))

/-- Nonnegative coefficients give a nonnegative form on `[0, 1]²`. -/
theorem bern2_nonneg {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ} {u v : ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ bern2 m n c u v :=
  bern2_ge hc hu0 hu1 hv0 hv1

end Bern2

/-! ## B. Rectangles in the `(Δ_σ, Δ_ε)` plane -/

section IslandRect

/-- A closed rectangle `[sLo, sHi] × [eLo, eHi]` in the `(Δ_σ, Δ_ε)` plane. -/
structure IslandRect where
  sLo : ℝ
  sHi : ℝ
  eLo : ℝ
  eHi : ℝ

namespace IslandRect

/-- Membership in the closed rectangle. -/
def Mem (R : IslandRect) (ds de : ℝ) : Prop :=
  R.sLo ≤ ds ∧ ds ≤ R.sHi ∧ R.eLo ≤ de ∧ de ≤ R.eHi

/-- Every point of a nondegenerate rectangle is the image of a point of `[0, 1]²` under the
affine map `(u, v) ↦ (sLo + (sHi - sLo) u, eLo + (eHi - eLo) v)`. -/
theorem exists_param (R : IslandRect) (hs : R.sLo < R.sHi) (he : R.eLo < R.eHi) {ds de : ℝ}
    (h : R.Mem ds de) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      ds = R.sLo + (R.sHi - R.sLo) * u ∧ de = R.eLo + (R.eHi - R.eLo) * v := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hw : 0 < R.sHi - R.sLo := by linarith
  have hh : 0 < R.eHi - R.eLo := by linarith
  refine ⟨(ds - R.sLo) / (R.sHi - R.sLo), (de - R.eLo) / (R.eHi - R.eLo),
    div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith),
    div_nonneg (by linarith) hh.le, (div_le_one hh).2 (by linarith), ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-- **Rectangle certificate (two-variable form of #32's strip certificate).** If `f` pulled back
to `[0, 1]²` is a Bernstein form whose coefficients are all at least `δ`, then `f ≥ δ` on the
rectangle. -/
theorem ge_of_bern2 (R : IslandRect) (hs : R.sLo < R.sHi) (he : R.eLo < R.eHi)
    {f : ℝ → ℝ → ℝ} {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ} {δ : ℝ}
    (hf : ∀ u v : ℝ, f (R.sLo + (R.sHi - R.sLo) * u) (R.eLo + (R.eHi - R.eLo) * v) =
      bern2 m n c u v)
    (hc : ∀ i j, δ ≤ c i j) {ds de : ℝ} (h : R.Mem ds de) : δ ≤ f ds de := by
  obtain ⟨u, v, hu0, hu1, hv0, hv1, rfl, rfl⟩ := R.exists_param hs he h
  rw [hf]
  exact bern2_ge hc hu0 hu1 hv0 hv1

/-- **Family version.** Coefficients that depend on a further parameter `t` in a set `T` (a
Casimir value, a dimension above a gap, a radial variable): if each coefficient is nonnegative
for every `t ∈ T`, the family is nonnegative on the rectangle for every `t ∈ T`. The
coefficients' positivity in `t` is certified separately, as #32 does on subintervals. -/
theorem family_nonneg_of_bern2 (R : IslandRect) (hs : R.sLo < R.sHi) (he : R.eLo < R.eHi)
    {T : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ} {m n : ℕ} {c : ℝ → Fin (m + 1) → Fin (n + 1) → ℝ}
    (hf : ∀ t ∈ T, ∀ u v : ℝ,
      f (R.sLo + (R.sHi - R.sLo) * u) (R.eLo + (R.eHi - R.eLo) * v) t = bern2 m n (c t) u v)
    (hc : ∀ t ∈ T, ∀ i j, 0 ≤ c t i j) {ds de : ℝ} (h : R.Mem ds de) :
    ∀ t ∈ T, 0 ≤ f ds de t := fun t ht =>
  R.ge_of_bern2 hs he (f := fun x y => f x y t) (hf t ht) (hc t ht) h

end IslandRect

/-- No point of the rectangle `R` solves `Sys`. -/
def RectExcludes (Sys : ℝ → ℝ → Prop) (R : IslandRect) : Prop :=
  ∀ ds de : ℝ, R.Mem ds de → ¬ Sys ds de

/-- **A `Λ = 3` mixed rectangle exclusion from one functional.** If one functional `α` satisfies
the hypotheses of `MixedCorrelator3DSolution.exclusion` at every point of `R` (identity positive,
isolated `σ`, `ε` and every continuum block nonnegative), no point of `R` carries a mixed
solution. -/
theorem mixedRectExcludes (R : IslandRect) (α : MixedVec)
    (hid : ∀ ds de, R.Mem ds de → 0 < mixedPair α (mixedIdentityVec ds de))
    (hiso : ∀ ds de, R.Mem ds de → ∀ S : MixedCorrelator3DSolution.{u, v} ds de, ∀ x y : ℝ,
      0 ≤ mixedPair α (S.epsBlock.vec x y) + x ^ 2 * mixedPair α S.sigBlock.vec)
    (hE : ∀ ds de, R.Mem ds de → ∀ S : MixedCorrelator3DSolution.{u, v} ds de, ∀ i, ∀ x y : ℝ,
      0 ≤ mixedPair α ((S.blockE i).vec x y))
    (hO : ∀ ds de, R.Mem ds de → ∀ S : MixedCorrelator3DSolution.{u, v} ds de, ∀ k,
      0 ≤ mixedPair α (S.blockO k).vec) :
    RectExcludes (fun ds de => Nonempty (MixedCorrelator3DSolution.{u, v} ds de)) R := by
  rintro ds de h ⟨S⟩
  exact S.exclusion α (hid ds de h) (hiso ds de h S) (hE ds de h S) (hO ds de h S)

/-- A rectangle exclusion for a weaker system excludes a stronger one. -/
theorem RectExcludes.mono {Sys Sys' : ℝ → ℝ → Prop} {R : IslandRect}
    (h : RectExcludes Sys R) (hS : ∀ ds de, Sys' ds de → Sys ds de) : RectExcludes Sys' R :=
  fun ds de hm hs => h ds de hm (hS ds de hs)

end IslandRect

/-! ## C. From a rectangle cover to the enclosure -/

section IslandCover

/-- No point of the closed slab `[a, b] × [c, d]` solves `Sys`. -/
def SlabExcluded (Sys : ℝ → ℝ → Prop) (a b c d : ℝ) : Prop :=
  ∀ ds de : ℝ, a ≤ ds → ds ≤ b → c ≤ de → de ≤ d → ¬ Sys ds de

/-- An empty slab (`b < a`) is excluded. -/
theorem slabExcluded_of_lt {Sys : ℝ → ℝ → Prop} {a b c d : ℝ} (h : b < a) :
    SlabExcluded Sys a b c d :=
  fun _ _ ha hb _ _ _ => absurd (ha.trans hb) (not_le.2 h)

/-- If every solution has `Δ_σ ≤ S1`, excluding `[a, S1] × [c, d]` excludes `[a, b] × [c, d]`
for every `b`. -/
theorem slabExcluded_of_frame {Sys : ℝ → ℝ → Prop} {a b c d S1 : ℝ}
    (hframe : ∀ ds de, Sys ds de → ds ≤ S1) (h : SlabExcluded Sys a S1 c d) :
    SlabExcluded Sys a b c d :=
  fun ds de ha _ hc hd hs => h ds de ha (hframe ds de hs) hc hd hs

/-- A finite grid of rectangles over the slab `[a, b] × [c, d]`: breakpoints `x 0 = a, …,
x K = b` and `y 0 = c, …, y L = d`, cells `[x k, x (k+1)] × [y l, y (l+1)]`. -/
structure SlabGrid (a b c d : ℝ) where
  K : ℕ
  L : ℕ
  hK : 0 < K
  hL : 0 < L
  x : ℕ → ℝ
  y : ℕ → ℝ
  hx0 : x 0 = a
  hxK : x K = b
  hy0 : y 0 = c
  hyL : y L = d

/-- One-dimensional covering: any `t` between `x 0` and `x K` (`K > 0`) lies in some
`[x k, x (k+1)]` with `k < K`. No monotonicity of `x` is needed. -/
theorem exists_cell_of_mem (x : ℕ → ℝ) :
    ∀ K : ℕ, 0 < K → ∀ t : ℝ, x 0 ≤ t → t ≤ x K → ∃ k < K, x k ≤ t ∧ t ≤ x (k + 1) := by
  intro K
  induction K with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ K ih =>
    intro _ t h0 h1
    by_cases hK : 0 < K ∧ t ≤ x K
    · obtain ⟨k, hk, hk0, hk1⟩ := ih hK.1 t h0 hK.2
      exact ⟨k, Nat.lt_succ_of_lt hk, hk0, hk1⟩
    · refine ⟨K, Nat.lt_succ_self K, ?_, h1⟩
      rcases Nat.eq_zero_or_pos K with rfl | hpos
      · exact h0
      · exact (not_le.1 fun h => hK ⟨hpos, h⟩).le

namespace SlabGrid

variable {a b c d : ℝ}

/-- The cell `(k, l)` of the grid. -/
def cell (G : SlabGrid a b c d) (k l : ℕ) : IslandRect := ⟨G.x k, G.x (k + 1), G.y l, G.y (l + 1)⟩

/-- **The grid covers its slab.** -/
theorem cover (G : SlabGrid a b c d) {ds de : ℝ} (h0 : a ≤ ds) (h1 : ds ≤ b) (h2 : c ≤ de)
    (h3 : de ≤ d) : ∃ k < G.K, ∃ l < G.L, (G.cell k l).Mem ds de := by
  obtain ⟨k, hk, hk0, hk1⟩ := exists_cell_of_mem G.x G.K G.hK ds (by rw [G.hx0]; exact h0)
    (by rw [G.hxK]; exact h1)
  obtain ⟨l, hl, hl0, hl1⟩ := exists_cell_of_mem G.y G.L G.hL de (by rw [G.hy0]; exact h2)
    (by rw [G.hyL]; exact h3)
  exact ⟨k, hk, l, hl, hk0, hk1, hl0, hl1⟩

/-- **Every cell excluded ⇒ the slab is excluded.** -/
theorem excluded (G : SlabGrid a b c d) {Sys : ℝ → ℝ → Prop}
    (h : ∀ k < G.K, ∀ l < G.L, RectExcludes Sys (G.cell k l)) : SlabExcluded Sys a b c d := by
  intro ds de h0 h1 h2 h3
  obtain ⟨k, hk, l, hl, hm⟩ := G.cover h0 h1 h2 h3
  exact h k hk l hl ds de hm

end SlabGrid

/-- **Cover ⇒ enclosure.** If every solution of `Sys` lies in the frame `[S0, S1] × [E0, E1]` and
the four slabs left, right, below and above the box are excluded, then `Sys` is enclosed in the
open box `(sLo, sHi) × (eLo, eHi)`. -/
theorem mixedIslandEnclosure_of_slabs {Sys : ℝ → ℝ → Prop} {S0 S1 E0 E1 sLo sHi eLo eHi : ℝ}
    (hframe : ∀ ds de, Sys ds de → S0 ≤ ds ∧ ds ≤ S1 ∧ E0 ≤ de ∧ de ≤ E1)
    (hL : SlabExcluded Sys S0 sLo E0 E1) (hR : SlabExcluded Sys sHi S1 E0 E1)
    (hB : SlabExcluded Sys sLo sHi E0 eLo) (hT : SlabExcluded Sys sLo sHi eHi E1) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi := by
  intro ds de hs
  obtain ⟨f0, f1, f2, f3⟩ := hframe ds de hs
  have h1 : sLo < ds := lt_of_not_ge fun h => hL ds de f0 h f2 f3 hs
  have h2 : ds < sHi := lt_of_not_ge fun h => hR ds de h f1 f2 f3 hs
  refine ⟨h1, h2, lt_of_not_ge fun h => hB ds de h1.le h2.le f2 h hs,
    lt_of_not_ge fun h => hT ds de h1.le h2.le h f3 hs⟩

/-- **Enclosure ⇒ the four slabs are excluded**, for any frame: the reduction loses nothing. -/
theorem slabs_of_mixedIslandEnclosure {Sys : ℝ → ℝ → Prop} {S0 S1 E0 E1 sLo sHi eLo eHi : ℝ}
    (hI : MixedIslandEnclosure Sys sLo sHi eLo eHi) :
    SlabExcluded Sys S0 sLo E0 E1 ∧ SlabExcluded Sys sHi S1 E0 E1 ∧
      SlabExcluded Sys sLo sHi E0 eLo ∧ SlabExcluded Sys sLo sHi eHi E1 := by
  refine ⟨fun ds de _ h _ _ hs => ?_, fun ds de h _ _ _ hs => ?_,
    fun ds de _ _ _ h hs => ?_, fun ds de _ _ h _ hs => ?_⟩
  · exact absurd h (not_le.2 (hI ds de hs).1)
  · exact absurd h (not_le.2 (hI ds de hs).2.1)
  · exact absurd h (not_le.2 (hI ds de hs).2.2.1)
  · exact absurd h (not_le.2 (hI ds de hs).2.2.2)

/-- **Equivalence under a frame.** -/
theorem mixedIslandEnclosure_iff_slabs {Sys : ℝ → ℝ → Prop} {S0 S1 E0 E1 sLo sHi eLo eHi : ℝ}
    (hframe : ∀ ds de, Sys ds de → S0 ≤ ds ∧ ds ≤ S1 ∧ E0 ≤ de ∧ de ≤ E1) :
    MixedIslandEnclosure Sys sLo sHi eLo eHi ↔
      SlabExcluded Sys S0 sLo E0 E1 ∧ SlabExcluded Sys sHi S1 E0 E1 ∧
        SlabExcluded Sys sLo sHi E0 eLo ∧ SlabExcluded Sys sLo sHi eHi E1 :=
  ⟨slabs_of_mixedIslandEnclosure, fun ⟨hL, hR, hB, hT⟩ =>
    mixedIslandEnclosure_of_slabs hframe hL hR hB hT⟩

end IslandCover

/-! ## D. The target box `[517/1000, 5195/10000] × [7/5, 57/40]` -/

section IsingIslandBox

/-- Lower `Δ_σ` edge of the target box. -/
def islandBoxSLo : ℝ := 517 / 1000

/-- Upper `Δ_σ` edge of the target box. -/
def islandBoxSHi : ℝ := 5195 / 10000

/-- Lower `Δ_ε` edge of the target box. -/
def islandBoxELo : ℝ := 7 / 5

/-- Upper `Δ_ε` edge of the target box (`1.425`). -/
def islandBoxEHi : ℝ := 57 / 40

/-- The island system: a CFT as in `IsingIslandData` with `Δ_σ` in #32's strip, whose
`(Δ_σ, Δ_ε)` also solves the mixed truncation `Mix` (to be supplied at higher derivative order,
packet P46-B). -/
def isingIslandSys (Mix : ℝ → ℝ → Prop) (ds de : ℝ) : Prop :=
  b4UniformStripLo ≤ ds ∧ ds ≤ b4UniformStripHi ∧ Nonempty (IsingIslandData ds de) ∧ Mix ds de

/-- **The frame is a theorem.** Every solution of `isingIslandSys Mix` lies in
`[1/2, 5184/10000] × [1/2, 73/50]`. -/
theorem isingIslandSys_frame (Mix : ℝ → ℝ → Prop) (ds de : ℝ) (h : isingIslandSys Mix ds de) :
    1 / 2 ≤ ds ∧ ds ≤ 5184 / 10000 ∧ 1 / 2 ≤ de ∧ de ≤ 73 / 50 := by
  obtain ⟨h0, h1, ⟨D⟩, -⟩ := h
  obtain ⟨⟨hd0, hd1⟩, -⟩ := D.strip_bounds h0 h1
  unfold b4UniformStripLo at h0
  unfold b4UniformStripHi at h1
  exact ⟨h0, h1, hd0.le, hd1.le⟩

/-- The right slab is empty: the strip ends at `5184/10000 < 5195/10000`. -/
theorem isingIslandSys_right_slab (Mix : ℝ → ℝ → Prop) :
    SlabExcluded (isingIslandSys Mix) islandBoxSHi (5184 / 10000) (1 / 2) (73 / 50) :=
  slabExcluded_of_lt (by unfold islandBoxSHi; norm_num)

/-- **The closed island from three slab exclusions.** Left `[1/2, 517/1000] × [1/2, 73/50]`,
below `[517/1000, 5184/10000] × [1/2, 7/5]`, above `[517/1000, 5184/10000] × [57/40, 73/50]`. -/
theorem isingIslandBox_enclosure {Mix : ℝ → ℝ → Prop}
    (hL : SlabExcluded (isingIslandSys Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50)) :
    MixedIslandEnclosure (isingIslandSys Mix) islandBoxSLo islandBoxSHi islandBoxELo
      islandBoxEHi := by
  have hfr := isingIslandSys_frame Mix
  have hS1 : ∀ ds de, isingIslandSys Mix ds de → ds ≤ 5184 / 10000 :=
    fun ds de h => (hfr ds de h).2.1
  exact mixedIslandEnclosure_of_slabs hfr hL (isingIslandSys_right_slab Mix)
    (slabExcluded_of_frame hS1 hB) (slabExcluded_of_frame hS1 hT)

/-- The three slab Props are also necessary: the reduction is an equivalence. -/
theorem isingIslandBox_enclosure_iff {Mix : ℝ → ℝ → Prop} :
    MixedIslandEnclosure (isingIslandSys Mix) islandBoxSLo islandBoxSHi islandBoxELo
        islandBoxEHi ↔
      SlabExcluded (isingIslandSys Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50) ∧
        SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo ∧
        SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50) := by
  refine ⟨fun hI => ?_, fun ⟨hL, hB, hT⟩ => isingIslandBox_enclosure hL hB hT⟩
  obtain ⟨hL, -, hB, hT⟩ := slabs_of_mixedIslandEnclosure (S0 := 1 / 2) (S1 := 5184 / 10000)
    (E0 := 1 / 2) (E1 := 73 / 50) hI
  exact ⟨hL, fun ds de h0 h1 h2 h3 => hB ds de h0 (h1.trans (by unfold islandBoxSHi; norm_num))
    h2 h3, fun ds de h0 h1 h2 h3 => hT ds de h0 (h1.trans (by unfold islandBoxSHi; norm_num))
    h2 h3⟩

/-- **The closed island from three grids with every cell excluded.** This is the exact shape of
certificate packet P46-C has to deliver. -/
theorem isingIslandBox_enclosure_of_grids {Mix : ℝ → ℝ → Prop}
    (GL : SlabGrid (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (GB : SlabGrid islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (GT : SlabGrid islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50))
    (hL : ∀ k < GL.K, ∀ l < GL.L, RectExcludes (isingIslandSys Mix) (GL.cell k l))
    (hB : ∀ k < GB.K, ∀ l < GB.L, RectExcludes (isingIslandSys Mix) (GB.cell k l))
    (hT : ∀ k < GT.K, ∀ l < GT.L, RectExcludes (isingIslandSys Mix) (GT.cell k l)) :
    MixedIslandEnclosure (isingIslandSys Mix) islandBoxSLo islandBoxSHi islandBoxELo
      islandBoxEHi :=
  isingIslandBox_enclosure (GL.excluded hL) (GB.excluded hB) (GT.excluded hT)

/-- A rectangle exclusion for the bare truncation `Mix` is one for the island system. -/
theorem rectExcludes_isingIslandSys {Mix : ℝ → ℝ → Prop} {R : IslandRect}
    (h : RectExcludes Mix R) : RectExcludes (isingIslandSys Mix) R :=
  h.mono fun _ _ hs => hs.2.2.2

/-- **The island capstone for the target box.** Under the three slab exclusions, every CFT of
`isingIslandSys Mix` has `17/500 < η < 39/1000` (`η = 2Δ_σ - 1`, with `η ≤ 46/1250` from the
strip), `5/8 < ν < 40/63`, and at `Δ_σ = 0.51815` a spin-2 primary below `307/100`. -/
theorem isingIslandBox_capstone {Mix : ℝ → ℝ → Prop} {ds de : ℝ}
    (hL : SlabExcluded (isingIslandSys Mix) (1 / 2) islandBoxSLo (1 / 2) (73 / 50))
    (hB : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) (1 / 2) islandBoxELo)
    (hT : SlabExcluded (isingIslandSys Mix) islandBoxSLo (5184 / 10000) islandBoxEHi (73 / 50))
    (hS : isingIslandSys Mix ds de) (D : IsingIslandData ds de) :
    (17 / 500 < isingEta ds ∧ isingEta ds < 39 / 1000 ∧ isingEta ds ≤ 46 / 1250) ∧
      (5 / 8 < isingNu de ∧ isingNu de < 40 / 63) ∧
      (ds = ising3dDeltaSigma → ∃ i, D.single.spin i = 2 ∧ D.single.dim i < (307 : ℝ) / 100) := by
  have hI := isingIslandBox_enclosure hL hB hT
  obtain ⟨⟨e0, e1, e2⟩, ⟨n0, -, n2⟩, s2⟩ :=
    ising_island_capstone hI hS D hS.1 hS.2.1
  unfold islandBoxSLo islandBoxSHi b4UniformStripHi at *
  unfold islandBoxELo at n0 s2
  unfold islandBoxEHi at n2
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨?_, ?_⟩, fun h => s2 h le_rfl⟩
  · have : (5 / 8 : ℝ) = 1 / (3 - 7 / 5) := by norm_num
    rw [this]
    exact lt_of_le_of_lt (le_max_right _ _) n0
  · have h := n2 (by norm_num)
    have : (1 : ℝ) / (3 - 57 / 40) = 40 / 63 := by norm_num
    rwa [this] at h

end IsingIslandBox

/-! ## E. The two-variable Bernstein step on a real functional -/

section IslandBernsteinExample

/-- The rectangle `[51/100, 5184/10000] × [9/10, 1]`. -/
def cert1IdentityRect : IslandRect := ⟨51 / 100, 5184 / 10000, 9 / 10, 1⟩

/-- Exact Bernstein coefficients (bidegree `(3, 3)`) of the identity term of `mixedCert1Alpha`
on `cert1IdentityRect`. Generated by exact rational arithmetic; every entry is `≥ 3/20`. -/
def cert1IdentityBern : Fin 4 → Fin 4 → ℝ :=
  ![![(28518309 : ℝ) / 12500000,
      (61706117 : ℝ) / 37500000,
      (35305207 : ℝ) / 37500000,
      (1906399 : ℝ) / 12500000],
    ![(377785347 : ℝ) / 156250000,
      (139106841 : ℝ) / 78125000,
      (167984817 : ℝ) / 156250000,
      (11115313 : ℝ) / 39062500],
    ![(4988265951 : ℝ) / 1953125000,
      (11223225673 : ℝ) / 5859375000,
      (3540564559 : ℝ) / 2929687500,
      (406600323 : ℝ) / 976562500],
    ![(16418040102 : ℝ) / 6103515625,
      (150150471349 : ℝ) / 73242187500,
      (98266914599 : ℝ) / 73242187500,
      (13376494283 : ℝ) / 24414062500]]

/-- The identity term of `mixedCert1Alpha` as an explicit polynomial in `(Δ_σ, Δ_ε)`. -/
theorem mixedCert1Alpha_identity_poly (ds de : ℝ) :
    mixedPair mixedCert1Alpha (mixedIdentityVec ds de) =
      -10 * (-4 * ds) + 73 / 100 * (-32 * ds * (ds - 1) * (2 * ds - 1)) +
      (343 / 100 * (-4 * de) + 9 / 50 * (-32 * de * (de - 1) * (2 * de - 1)) +
        1 / 100 * (32 * de * (de - 1))) +
      (61 / 25 * (-4 * ((ds + de) / 2)) +
        67 / 100 * (-32 * ((ds + de) / 2) * ((ds + de) / 2 - 1) * (2 * ((ds + de) / 2) - 1)) +
        1 / 50 * (32 * ((ds + de) / 2) * ((ds + de) / 2 - 1))) +
      (-81 / 100 * 1 + -3 / 25 * (16 * ((ds + de) / 2) ^ 2 - 8 * ((ds + de) / 2))) := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedCert1Alpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  simp

/-- The pull-back of the identity term to `[0, 1]²` is the Bernstein form `cert1IdentityBern`. -/
theorem mixedCert1Alpha_identity_bern (u v : ℝ) :
    mixedPair mixedCert1Alpha (mixedIdentityVec
        (cert1IdentityRect.sLo + (cert1IdentityRect.sHi - cert1IdentityRect.sLo) * u)
        (cert1IdentityRect.eLo + (cert1IdentityRect.eHi - cert1IdentityRect.eLo) * v)) =
      bern2 3 3 cert1IdentityBern u v := by
  rw [mixedCert1Alpha_identity_poly]
  simp [bern2, bern, Fin.sum_univ_succ, cert1IdentityBern, cert1IdentityRect, Nat.choose]
  ring

theorem cert1IdentityBern_ge (i j : Fin 4) : (3 / 20 : ℝ) ≤ cert1IdentityBern i j := by
  fin_cases i <;> fin_cases j <;> simp [cert1IdentityBern] <;> norm_num

/-- **The identity term of the P9 certificate is `≥ 3/20` on the whole rectangle
`[51/100, 5184/10000] × [9/10, 1]`**, by the two-variable Bernstein certificate. -/
theorem mixedCert1Alpha_identity_rect {ds de : ℝ} (h : cert1IdentityRect.Mem ds de) :
    (3 / 20 : ℝ) ≤ mixedPair mixedCert1Alpha (mixedIdentityVec ds de) :=
  cert1IdentityRect.ge_of_bern2 (by unfold cert1IdentityRect; norm_num)
    (by unfold cert1IdentityRect; norm_num) (f := fun x y => mixedPair mixedCert1Alpha
      (mixedIdentityVec x y)) mixedCert1Alpha_identity_bern cert1IdentityBern_ge h

/-- Non-vacuity: the identity term is negative at `(1/2, 1)`, so the certified rectangle cannot
be stretched to `Δ_σ = 1/2`. -/
theorem mixedCert1Alpha_identity_neg_corner :
    mixedPair mixedCert1Alpha (mixedIdentityVec (1 / 2) 1) < 0 := by
  rw [mixedCert1Alpha_identity_poly]
  norm_num

end IslandBernsteinExample

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
