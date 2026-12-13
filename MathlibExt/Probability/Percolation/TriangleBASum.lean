/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBASplit

/-!
# Barsky–Aizenman (1991), Lemma 3.4, summed over sites, in a box

`TriangleBASplit` proves Lemma 3.4 of Barsky–Aizenman (1991) per site `x` inside a finite
`S ∋ 0`: `⟪ℙ(𝓔_s(x, y, z))⟫_S ≥ I - II - IIIA - IIIB`. This file sums that bound over the sites
`x` of a finite set `X`, with `y = x + a` and `z = x + b` (BA91 (3.17)–(3.19)), and bounds each
correction by a sup of the joint magnetization times an open-triangle sum, still with no
hypotheses on `p` or on the lattice.

## i. Overview

Write `τ` for the connection probabilities inside `S` (`tbx_tau`), `m` for the joint
magnetization `tbs_mJ` and `τ₂` for the green-free pair connection `tbs_tau2`. The two inputs are

* `tbx_tau2_le` (BA91 (2.14) at the origin): `τ₂(x, u) ≤ ∑_v τ₂(v, v) τ(v, x) τ(v, u)`;
* `tbx_II_le`: if `m ≤ M̄` everywhere, then
  `m(z) ∑_u τ(y, u) m(u) τ₂(x, u) ≤ M̄² ∑_v τ₂(v, v) ∑_u τ(v, x) τ(v, u) τ(y, u)`;

and summing over `x` with `y = x + a`, the inner sum becomes the box open triangle
`∑_{x, u} τ(v, x) τ(v, u) τ(x + a, u)`, the finite-volume form of BA91's `∇(a)`. The `IIIB` term
is bounded per site by `M̄² τ₂(x, x) ∑_{u, v} τ(x + b, u) τ(x + a, v) τ(v, u)`, an open triangle at
displacement `a - b`. The headline:

* `tbx_lemma34_sum`: if `m ≤ M̄`, the open triangles at `a`, at `b` (uniformly in the base site
  `v ∈ S`) and at `a - b` (uniformly in `x ∈ X`) are at most `Nₐ`, `N_b`, `N_{ab}`, and
  `x + a ∈ S` for `x ∈ X`, then
  `∑_{x ∈ X} ⟪ℙ(𝓔_s(x, x + a, x + b))⟫_S ≥ ∑_{x ∈ X} m(x + a) m(x + b) τ₂(x, x)
    - M̄² (Nₐ + N_b) ∑_{v ∈ S} τ₂(v, v) - M̄² N_{ab} ∑_{x ∈ X} τ₂(x, x)`.

`∑_v τ₂(v, v)` is the box version of `∂_h M`. Section D bounds the box open triangles by the
infinite-volume open triangle `∇_p(c)` (`anT_openTriangle`): `τ_S ≤ τ` and translation invariance
give `tbx_boxTriangle_le`, `tbx_boxTriangle3_le`, and Cauchy–Schwarz for the positive-definite `τ`
gives `∇_p(c) ≤ ∇_p` (`tbx_openTriangle_le_triangle`), so under the triangle condition

* `tbx_lemma34_sum_nabla`: `∑_{x ∈ X} ⟪ℙ(𝓔_s(x, x + a, x + b))⟫_S ≥
  ∑_x m(x + a) m(x + b) τ₂(x, x) - M̄² (∇(a) + ∇(b)) ∑_v τ₂(v, v) - M̄² ∇(b - a) ∑_x τ₂(x, x)`.

The box limit (`m_S ≤ M`, `m_S(u) → M`, `∑_v τ₂(v, v) → ∂_h M`) and Lemma 3.2 are NOT done here.

## ii. Key results

- `tbx_tau2_le` : the green-free tree-graph bound for `τ₂`
- `tbx_II_le`, `tbx_IIIB_le` : the per-site bounds on the corrections
- `tbx_lemma34_sum` : Lemma 3.4 summed over a finite set of sites, in a box
- `tbx_openTriangle_le_triangle` : `∇_p(c) ≤ ∇_p`
- `tbx_lemma34_sum_nabla` : the summed bound with infinite-volume open triangles

## iii. Table of contents

- A. Connection probabilities inside a box
- B. Per-site bounds on the corrections
- C. The summed bound
- D. Comparison with the infinite-volume open triangle

## iv. References

- D. J. Barsky, M. Aizenman, *Percolation critical exponents under the triangle condition*,
  Ann. Probab. 19 (1991) 1520–1536, Lemma 3.4, (3.17)–(3.19)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Connection probabilities inside a box -/

/-- `τ_S(a, b) = ℙ(a ↔ b inside S)`. -/
noncomputable def tbx_tau (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (a b : Site d) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real
    (withinConnEvent d (S : Set (Site d)) a b)

theorem tbx_tau_nonneg (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (a b : Site d) :
    0 ≤ tbx_tau p hp S a b :=
  measureReal_nonneg

theorem tbx_mJ_nonneg (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (u : Site d) : 0 ≤ tbs_mJ p hp S γ u :=
  tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg

/-- `m_S(u) ≤ 1`. -/
theorem tbx_mJ_le_one (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (u : Site d) : tbs_mJ p hp S γ u ≤ 1 := by
  unfold tbs_mJ
  rw [← tbg_gAvg_const S γ 1]
  exact tbg_gAvg_mono S hγ0 hγ1 fun _ => measureReal_le_one

theorem tbx_tau2_nonneg (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (x u : Site d) : 0 ≤ tbs_tau2 p hp S γ x u :=
  tbs_gAvg_nonneg S hγ0 hγ1 fun _ => measureReal_nonneg

/-- **Green-free tree-graph bound for `τ₂`** (Barsky–Aizenman (1991), (2.14) at the origin):
`τ₂(x, u) ≤ ∑_{v ∈ S} τ₂(v, v) τ(v, x) τ(v, u)`. -/
theorem tbx_tau2_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (x u : Site d) :
    tbs_tau2 p hp S γ x u ≤
      ∑ v ∈ S, tbs_tau2 p hp S γ v v * tbx_tau p hp S v x * tbx_tau p hp S v u := by
  have h := tbs_treeGraph_greenFree_avg p hp S hγ0 hγ1 (origin d) x u
  unfold tbs_tau2 tbx_tau
  simpa only [Set.inter_self] using h

/-! ## B. Per-site bounds on the corrections -/

/-- **The `II` and `IIIA` corrections, per site.** If `m ≤ M̄` everywhere, then
`m(z) ∑_u τ(y, u) m(u) τ₂(x, u) ≤ M̄² ∑_v τ₂(v, v) ∑_u τ(v, x) τ(v, u) τ(y, u)`. -/
theorem tbx_II_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {Mb : ℝ} (hm : ∀ u, tbs_mJ p hp S γ u ≤ Mb) (x y z : Site d) :
    tbs_mJ p hp S γ z * ∑ u ∈ S, tbx_tau p hp S y u * tbs_mJ p hp S γ u *
        tbs_tau2 p hp S γ x u ≤
      Mb ^ 2 * ∑ v ∈ S, tbs_tau2 p hp S γ v v *
        ∑ u ∈ S, tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S y u := by
  set τ := tbx_tau p hp S
  set m := tbs_mJ p hp S γ
  set t2 := tbs_tau2 p hp S γ
  have hm0 : ∀ u, 0 ≤ m u := tbx_mJ_nonneg p hp S hγ0 hγ1
  have hτ0 : ∀ a b, 0 ≤ τ a b := tbx_tau_nonneg p hp S
  have ht0 : ∀ a b, 0 ≤ t2 a b := tbx_tau2_nonneg p hp S hγ0 hγ1
  have hMb : 0 ≤ Mb := (hm0 z).trans (hm z)
  have hsum : ∑ u ∈ S, τ y u * m u * t2 x u ≤
      Mb * ∑ u ∈ S, τ y u * ∑ v ∈ S, t2 v v * τ v x * τ v u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h1 : τ y u * m u ≤ τ y u * Mb := mul_le_mul_of_nonneg_left (hm u) (hτ0 _ _)
    have h2 : t2 x u ≤ ∑ v ∈ S, t2 v v * τ v x * τ v u := tbx_tau2_le p hp S hγ0 hγ1 x u
    calc τ y u * m u * t2 x u ≤ τ y u * Mb * ∑ v ∈ S, t2 v v * τ v x * τ v u :=
          mul_le_mul h1 h2 (ht0 _ _) (mul_nonneg (hτ0 _ _) hMb)
      _ = _ := by ring
  have hswap : ∑ u ∈ S, τ y u * ∑ v ∈ S, t2 v v * τ v x * τ v u =
      ∑ v ∈ S, t2 v v * ∑ u ∈ S, τ v x * τ v u * τ y u := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
  have hS0 : 0 ≤ ∑ u ∈ S, τ y u * m u * t2 x u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hτ0 _ _) (hm0 _)) (ht0 _ _)
  calc m z * ∑ u ∈ S, τ y u * m u * t2 x u ≤ Mb * ∑ u ∈ S, τ y u * m u * t2 x u :=
        mul_le_mul_of_nonneg_right (hm z) hS0
    _ ≤ Mb * (Mb * ∑ u ∈ S, τ y u * ∑ v ∈ S, t2 v v * τ v x * τ v u) :=
        mul_le_mul_of_nonneg_left hsum hMb
    _ = _ := by rw [hswap]; ring

/-- **The `IIIB` correction, per site.** If `m ≤ M̄` everywhere, then
`τ₂(x, x) ∑_u τ(z, u) m(u) ∑_v τ(y, v) τ(v, u) m(v)
  ≤ M̄² τ₂(x, x) ∑_{u, v} τ(z, u) τ(y, v) τ(v, u)`. -/
theorem tbx_IIIB_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {Mb : ℝ} (hm : ∀ u, tbs_mJ p hp S γ u ≤ Mb) (x y z : Site d) :
    tbs_tau2 p hp S γ x x * ∑ u ∈ S, tbx_tau p hp S z u * tbs_mJ p hp S γ u *
        ∑ v ∈ S, tbx_tau p hp S y v * tbx_tau p hp S v u * tbs_mJ p hp S γ v ≤
      Mb ^ 2 * tbs_tau2 p hp S γ x x *
        ∑ u ∈ S, ∑ v ∈ S, tbx_tau p hp S z u * tbx_tau p hp S y v * tbx_tau p hp S v u := by
  set τ := tbx_tau p hp S
  set m := tbs_mJ p hp S γ
  have hm0 : ∀ u, 0 ≤ m u := tbx_mJ_nonneg p hp S hγ0 hγ1
  have hτ0 : ∀ a b, 0 ≤ τ a b := tbx_tau_nonneg p hp S
  have hMb : 0 ≤ Mb := (hm0 x).trans (hm x)
  have ht : 0 ≤ tbs_tau2 p hp S γ x x := tbx_tau2_nonneg p hp S hγ0 hγ1 x x
  have hin : ∑ u ∈ S, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v ≤
      Mb ^ 2 * ∑ u ∈ S, ∑ v ∈ S, τ z u * τ y v * τ v u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : τ z u * m u ≤ τ z u * Mb := mul_le_mul_of_nonneg_left (hm u) (hτ0 _ _)
    have h2 : τ y v * τ v u * m v ≤ τ y v * τ v u * Mb :=
      mul_le_mul_of_nonneg_left (hm v) (mul_nonneg (hτ0 _ _) (hτ0 _ _))
    calc τ z u * m u * (τ y v * τ v u * m v) ≤ τ z u * Mb * (τ y v * τ v u * Mb) :=
          mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (hτ0 _ _) (hτ0 _ _)) (hm0 _))
            (mul_nonneg (hτ0 _ _) hMb)
      _ = _ := by ring
  calc tbs_tau2 p hp S γ x x * ∑ u ∈ S, τ z u * m u * ∑ v ∈ S, τ y v * τ v u * m v
      ≤ tbs_tau2 p hp S γ x x * (Mb ^ 2 * ∑ u ∈ S, ∑ v ∈ S, τ z u * τ y v * τ v u) :=
        mul_le_mul_of_nonneg_left hin ht
    _ = _ := by ring

/-! ## C. The summed bound -/

/-- Summing the `II` bound over `x ∈ X` with `y = x + a`:
`∑_x m(x + b) ∑_u τ(x + a, u) m(u) τ₂(x, u) ≤ M̄² N ∑_v τ₂(v, v)` when the box open triangle at
displacement `a` is at most `N` uniformly in the base site `v ∈ S`. -/
theorem tbx_II_sum_le (p : ℝ≥0) (hp : p ≤ 1) (S X : Finset (Site d)) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {Mb N : ℝ} (hm : ∀ u, tbs_mJ p hp S γ u ≤ Mb) (a b : Site d)
    (hN : ∀ v ∈ S, ∑ x ∈ X, ∑ u ∈ S,
      tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S (x + a) u ≤ N) :
    ∑ x ∈ X, tbs_mJ p hp S γ (x + b) * ∑ u ∈ S, tbx_tau p hp S (x + a) u *
        tbs_mJ p hp S γ u * tbs_tau2 p hp S γ x u ≤
      Mb ^ 2 * N * ∑ v ∈ S, tbs_tau2 p hp S γ v v := by
  set τ := tbx_tau p hp S
  set t2 := tbs_tau2 p hp S γ
  have hMb : 0 ≤ Mb := (tbx_mJ_nonneg p hp S hγ0 hγ1 a).trans (hm a)
  calc _ ≤ ∑ x ∈ X, Mb ^ 2 * ∑ v ∈ S, t2 v v * ∑ u ∈ S, τ v x * τ v u * τ (x + a) u :=
        Finset.sum_le_sum fun x _ => tbx_II_le p hp S hγ0 hγ1 hm x (x + a) (x + b)
    _ = Mb ^ 2 * ∑ v ∈ S, t2 v v * ∑ x ∈ X, ∑ u ∈ S, τ v x * τ v u * τ (x + a) u := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ Mb ^ 2 * ∑ v ∈ S, t2 v v * N := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hN v hv) (tbx_tau2_nonneg p hp S hγ0 hγ1 v v)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **Barsky–Aizenman (1991), Lemma 3.4, summed over sites, in a box.** Let `S ∋ 0` be finite,
`X` a finite set of sites with `x + a ∈ S` for `x ∈ X`, and `γ ∈ [0, 1]`. If the joint
magnetization is at most `M̄`, the box open triangles at displacements `a` and `b` are at most
`Nₐ` and `N_b` uniformly in the base site `v ∈ S`, and the open triangle at `a - b` is at most
`N_{ab}` uniformly in `x ∈ X`, then
`∑_{x ∈ X} ⟪ℙ(𝓔_s(x, x + a, x + b))⟫_S ≥ ∑_{x ∈ X} m(x + a) m(x + b) τ₂(x, x)
  - M̄² (Nₐ + N_b) ∑_{v ∈ S} τ₂(v, v) - M̄² N_{ab} ∑_{x ∈ X} τ₂(x, x)`. -/
theorem tbx_lemma34_sum (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (X : Finset (Site d)) (a b : Site d)
    (hXa : ∀ x ∈ X, x + a ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {Mb Na Nb Nab : ℝ}
    (hm : ∀ u, tbs_mJ p hp S γ u ≤ Mb)
    (hNa : ∀ v ∈ S, ∑ x ∈ X, ∑ u ∈ S,
      tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S (x + a) u ≤ Na)
    (hNb : ∀ v ∈ S, ∑ x ∈ X, ∑ u ∈ S,
      tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S (x + b) u ≤ Nb)
    (hNab : ∀ x ∈ X, ∑ u ∈ S, ∑ v ∈ S,
      tbx_tau p hp S (x + b) u * tbx_tau p hp S (x + a) v * tbx_tau p hp S v u ≤ Nab) :
    ∑ x ∈ X, tbs_mJ p hp S γ (x + a) * tbs_mJ p hp S γ (x + b) * tbs_tau2 p hp S γ x x -
        Mb ^ 2 * (Na + Nb) * ∑ v ∈ S, tbs_tau2 p hp S γ v v -
        Mb ^ 2 * Nab * ∑ x ∈ X, tbs_tau2 p hp S γ x x ≤
      ∑ x ∈ X, tbs_PEs p hp S γ x (x + a) (x + b) := by
  set τ := tbx_tau p hp S
  set m := tbs_mJ p hp S γ
  set t2 := tbs_tau2 p hp S γ
  have hMb : 0 ≤ Mb := (tbx_mJ_nonneg p hp S hγ0 hγ1 a).trans (hm a)
  -- the per-site bound, with the four terms named
  set II : Site d → ℝ := fun x => m (x + b) * ∑ u ∈ S, τ (x + a) u * m u * t2 x u
  set IIIA : Site d → ℝ := fun x => m (x + a) * ∑ u ∈ S, τ (x + b) u * m u * t2 x u
  set IIIB : Site d → ℝ := fun x => t2 x x * ∑ u ∈ S, τ (x + b) u * m u *
    ∑ v ∈ S, τ (x + a) v * τ v u * m v
  have hsite : ∀ x ∈ X, m (x + a) * m (x + b) * t2 x x - II x - IIIA x - IIIB x ≤
      tbs_PEs p hp S γ x (x + a) (x + b) := fun x hx =>
    tbs_lemma34_box p hp hoS (hXa x hx) x (x + b) hγ0 hγ1
  have hII : ∑ x ∈ X, II x ≤ Mb ^ 2 * Na * ∑ v ∈ S, t2 v v :=
    tbx_II_sum_le p hp S X hγ0 hγ1 hm a b hNa
  have hIIIA : ∑ x ∈ X, IIIA x ≤ Mb ^ 2 * Nb * ∑ v ∈ S, t2 v v :=
    tbx_II_sum_le p hp S X hγ0 hγ1 hm b a hNb
  have hIIIB : ∑ x ∈ X, IIIB x ≤ Mb ^ 2 * Nab * ∑ x ∈ X, t2 x x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    refine (tbx_IIIB_le p hp S hγ0 hγ1 hm x (x + a) (x + b)).trans ?_
    have ht : 0 ≤ t2 x x := tbx_tau2_nonneg p hp S hγ0 hγ1 x x
    calc Mb ^ 2 * t2 x x * ∑ u ∈ S, ∑ v ∈ S, τ (x + b) u * τ (x + a) v * τ v u
        ≤ Mb ^ 2 * t2 x x * Nab := mul_le_mul_of_nonneg_left (hNab x hx) (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hsite
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have e : Mb ^ 2 * (Na + Nb) * ∑ v ∈ S, t2 v v =
      Mb ^ 2 * Na * ∑ v ∈ S, t2 v v + Mb ^ 2 * Nb * ∑ v ∈ S, t2 v v := by ring
  rw [e]
  linarith

/-! ## D. Comparison with the infinite-volume open triangle -/

/-- `τ_S(a, b) ≤ τ(a, b)`. -/
theorem tbx_tau_le_conn (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (a b : Site d) :
    tbx_tau p hp S a b ≤ tri_conn d p a b := by
  have h := tbr_within_le_conn (p := (p : ℝ)) (by exact_mod_cast hp)
    (by rw [Real.toNNReal_coe]; exact hp) (S : Set (Site d)) a b
  unfold tbx_tau
  convert h using 3; simp

/-- `τ_S ≤ τ`, in `ℝ≥0∞`. -/
theorem tbx_ofReal_tau_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (a b : Site d) :
    ENNReal.ofReal (tbx_tau p hp S a b) ≤ ENNReal.ofReal (tri_conn d p a b) :=
  ENNReal.ofReal_le_ofReal (tbx_tau_le_conn p hp S a b)

/-- The box open triangle at displacement `a`, from base site `v`, is at most `∇_p(a)`. -/
theorem tbx_boxTriangle_le (p : ℝ≥0) (hp : p ≤ 1) (S X : Finset (Site d)) (v a : Site d) :
    ENNReal.ofReal (∑ x ∈ X, ∑ u ∈ S,
      tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S (x + a) u) ≤
      anT_openTriangle d p a := by
  set c : Site d → Site d → ℝ≥0∞ := fun x y => ENNReal.ofReal (tri_conn d p x y)
  have h0 : ∀ x y, 0 ≤ tbx_tau p hp S x y := tbx_tau_nonneg p hp S
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)]
  have step1 : ∀ x, ENNReal.ofReal (∑ u ∈ S,
      tbx_tau p hp S v x * tbx_tau p hp S v u * tbx_tau p hp S (x + a) u) ≤
      ∑' u, c v x * c v u * c (x + a) u := by
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)]
    refine (Finset.sum_le_sum fun u _ => ?_).trans (sum_le_tsum S)
    rw [ENNReal.ofReal_mul (mul_nonneg (h0 _ _) (h0 _ _)), ENNReal.ofReal_mul (h0 _ _)]
    gcongr <;> exact tbx_ofReal_tau_le p hp S _ _
  refine (Finset.sum_le_sum fun x _ => step1 x).trans ((sum_le_tsum X).trans ?_)
  refine le_of_eq ?_
  have hT : ∀ x y w : Site d, c (x + w) (y + w) = c x y := fun x y w => by
    simp only [c, anT_conn_add_add]
  have hC : ∀ x y : Site d, c x y = c y x := fun x y => by simp only [c, anT_conn_comm]
  have ho : origin d = 0 := rfl
  unfold anT_openTriangle
  rw [tsum_comm]
  calc ∑' u, ∑' x, c v x * c v u * c (x + a) u
      = ∑' A, ∑' x, c v x * c v (A + v) * c (x + a) (A + v) :=
        ((Equiv.addRight v).tsum_eq (fun u => ∑' x, c v x * c v u * c (x + a) u)).symm
    _ = ∑' A, ∑' B, c v (B + (v - a)) * c v (A + v) * c (B + (v - a) + a) (A + v) :=
        tsum_congr fun A => ((Equiv.addRight (v - a)).tsum_eq
          (fun x => c v x * c v (A + v) * c (x + a) (A + v))).symm
    _ = _ := by
        refine tsum_congr fun A => tsum_congr fun B => ?_
        have e1 : c v (A + v) = c (origin d) A := by
          rw [ho, ← hT 0 A v, zero_add]
        have e2 : c (B + (v - a) + a) (A + v) = c A B := by
          rw [add_assoc, sub_add_cancel, hT, hC]
        have e3 : c v (B + (v - a)) = c B a := by
          have h := hT a B (v - a)
          rw [add_sub_cancel] at h
          rw [h, hC]
        rw [e1, e2, e3]; ring

/-- The box open triangle closing `x + a`, `x + b` is at most `∇_p(b - a)`. -/
theorem tbx_boxTriangle3_le (p : ℝ≥0) (hp : p ≤ 1) (S : Finset (Site d)) (x a b : Site d) :
    ENNReal.ofReal (∑ u ∈ S, ∑ v ∈ S,
      tbx_tau p hp S (x + b) u * tbx_tau p hp S (x + a) v * tbx_tau p hp S v u) ≤
      anT_openTriangle d p (b - a) := by
  set c : Site d → Site d → ℝ≥0∞ := fun x y => ENNReal.ofReal (tri_conn d p x y)
  have h0 : ∀ x y, 0 ≤ tbx_tau p hp S x y := tbx_tau_nonneg p hp S
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)]
  have step1 : ∀ u, ENNReal.ofReal (∑ v ∈ S,
      tbx_tau p hp S (x + b) u * tbx_tau p hp S (x + a) v * tbx_tau p hp S v u) ≤
      ∑' v, c (x + b) u * c (x + a) v * c v u := by
    intro u
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)]
    refine (Finset.sum_le_sum fun v _ => ?_).trans (sum_le_tsum S)
    rw [ENNReal.ofReal_mul (mul_nonneg (h0 _ _) (h0 _ _)), ENNReal.ofReal_mul (h0 _ _)]
    gcongr <;> exact tbx_ofReal_tau_le p hp S _ _
  refine (Finset.sum_le_sum fun u _ => step1 u).trans ((sum_le_tsum S).trans ?_)
  refine le_of_eq ?_
  have hT : ∀ x y w : Site d, c (x + w) (y + w) = c x y := fun x y w => by
    simp only [c, anT_conn_add_add]
  have hC : ∀ x y : Site d, c x y = c y x := fun x y => by simp only [c, anT_conn_comm]
  have ho : origin d = 0 := rfl
  unfold anT_openTriangle
  rw [tsum_comm]
  calc ∑' v, ∑' u, c (x + b) u * c (x + a) v * c v u
      = ∑' A, ∑' u, c (x + b) u * c (x + a) (A + (x + a)) * c (A + (x + a)) u :=
        ((Equiv.addRight (x + a)).tsum_eq
          (fun v => ∑' u, c (x + b) u * c (x + a) v * c v u)).symm
    _ = ∑' A, ∑' B, c (x + b) (B + (x + a)) * c (x + a) (A + (x + a)) *
          c (A + (x + a)) (B + (x + a)) :=
        tsum_congr fun A => ((Equiv.addRight (x + a)).tsum_eq
          (fun u => c (x + b) u * c (x + a) (A + (x + a)) * c (A + (x + a)) u)).symm
    _ = _ := by
        refine tsum_congr fun A => tsum_congr fun B => ?_
        have e1 : c (x + a) (A + (x + a)) = c (origin d) A := by
          rw [ho, ← hT 0 A (x + a), zero_add]
        have e2 : c (A + (x + a)) (B + (x + a)) = c A B := hT A B (x + a)
        have e3 : c (x + b) (B + (x + a)) = c B (b - a) := by
          have h := hT B (b - a) (x + a)
          rw [show b - a + (x + a) = x + b by abel] at h
          rw [hC, h]
        rw [e1, e2, e3]; ring

/-- A real sum whose `ofReal` is below a finite `∇` is below `∇.toReal`. -/
theorem tbx_le_toReal {s : ℝ} {N : ℝ≥0∞} (hN : N < ⊤)
    (h : ENNReal.ofReal s ≤ N) : s ≤ N.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hN.ne).mp h

/-- **The open triangle is bounded by the triangle**: `∇_p(c) ≤ ∇_p`, by Cauchy–Schwarz for
the positive-definite kernel `τ` (`anT_tsum_cauchySchwarz`). -/
theorem tbx_openTriangle_le_triangle (p : ℝ) (c : Site d) :
    anT_openTriangle d p c ≤ tri_triangle d p := by
  set one : Site d → ℝ≥0∞ := fun _ => 1 with hone
  have hQ : anT_weightTriangle d p one = tri_triangle d p := by
    simp only [anT_weightTriangle, tri_triangle, hone, one_mul]
    exact tsum_congr fun a => tsum_congr fun b => by rw [anT_conn_comm p (origin d) b]
  have h := anT_tsum_cauchySchwarz p (fun a => ENNReal.ofReal (tri_conn d p (origin d) a))
    (fun b => ENNReal.ofReal (tri_conn d p b c)) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ => ENNReal.ofReal_ne_top)
  have e1 : (∑' a : Site d, ∑' b : Site d, ENNReal.ofReal (tri_conn d p (origin d) a) *
      ENNReal.ofReal (tri_conn d p a b) * ENNReal.ofReal (tri_conn d p (origin d) b)) =
      anT_weightTriangle d p one := by
    simp only [anT_weightTriangle, hone, one_mul]
  have e2 : (∑' a : Site d, ∑' b : Site d, ENNReal.ofReal (tri_conn d p a c) *
      ENNReal.ofReal (tri_conn d p a b) * ENNReal.ofReal (tri_conn d p b c)) =
      anT_weightTriangle d p one := by
    rw [← anT_weightTriangle_shift p one c]
    simp only [hone, one_mul]
  rw [e1, e2, hQ] at h
  refine anT_ennreal_le_of_sq_le (h.trans (le_of_eq ?_))
  rw [sq]

/-- **Barsky–Aizenman (1991), Lemma 3.4, summed, with open triangles** (BA91 (3.17)–(3.19) in a
box). Under the triangle condition `∇_p < ∞`, for finite `S ∋ 0`, `X` with `x + a ∈ S` on `X`,
`γ ∈ [0, 1]` and `m_S ≤ M̄`,
`∑_{x ∈ X} ⟪ℙ(𝓔_s(x, x + a, x + b))⟫_S ≥ ∑_{x ∈ X} m(x + a) m(x + b) τ₂(x, x)
  - M̄² (∇(a) + ∇(b)) ∑_{v ∈ S} τ₂(v, v) - M̄² ∇(b - a) ∑_{x ∈ X} τ₂(x, x)`. -/
theorem tbx_lemma34_sum_nabla (p : ℝ≥0) (hp : p ≤ 1) {S : Finset (Site d)}
    (hoS : origin d ∈ (S : Set (Site d))) (X : Finset (Site d)) (a b : Site d)
    (hXa : ∀ x ∈ X, x + a ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {Mb : ℝ}
    (hm : ∀ u, tbs_mJ p hp S γ u ≤ Mb) (hT : tri_triangle d p < ⊤) :
    ∑ x ∈ X, tbs_mJ p hp S γ (x + a) * tbs_mJ p hp S γ (x + b) * tbs_tau2 p hp S γ x x -
        Mb ^ 2 * ((anT_openTriangle d p a).toReal + (anT_openTriangle d p b).toReal) *
          ∑ v ∈ S, tbs_tau2 p hp S γ v v -
        Mb ^ 2 * (anT_openTriangle d p (b - a)).toReal * ∑ x ∈ X, tbs_tau2 p hp S γ x x ≤
      ∑ x ∈ X, tbs_PEs p hp S γ x (x + a) (x + b) := by
  have hfin : ∀ c, anT_openTriangle d p c < ⊤ := fun c =>
    (tbx_openTriangle_le_triangle (p : ℝ) c).trans_lt hT
  refine tbx_lemma34_sum p hp hoS X a b hXa hγ0 hγ1 hm (fun v _ => ?_) (fun v _ => ?_)
    (fun x _ => ?_)
  · exact tbx_le_toReal (hfin a) (tbx_boxTriangle_le p hp S X v a)
  · exact tbx_le_toReal (hfin b) (tbx_boxTriangle_le p hp S X v b)
  · exact tbx_le_toReal (hfin (b - a)) (tbx_boxTriangle3_le p hp S x a b)

end Percolation

end StatMech
