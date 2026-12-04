/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching

/-!
# Newman's Gaussian upper bound, and the diagonal of #117's three-vertex diagram (P35-C6b)

Two pieces of pure finite-graph random-current algebra for the ADC programme.

## A. Newman's Gaussian upper bound (proved, any finite graph, `β ≥ 0`, `J ≥ 0`)

* `exists_currentConnected_of_sources`: handshaking on the cluster of a source. If `∂n = A` and
  `a ∈ A`, then `a ↔ b` in `n` for some `b ∈ A \ {a}`.
* `currentSum_mul_empty_le_sum`: `Z(A) Z(∅) ≤ Σ_{b ∈ A \ {a}} Z(A ∆ ab) Z(ab)`. By handshaking,
  `1 ≤ Σ_b 1[a ↔ b in n₁ + n₂]` whenever `∂n₁ = A`, and by switching
  `Z^{A,∅}[a ↔ b] = Z(A ∆ ab) Z(ab)` (`doubleCurrentEventSum_conn_eq_mul`).
* `newman_gaussian_upper`: `⟨σ_A⟩ ≤ Σ_{b ∈ A \ {a}} ⟨σ_a σ_b⟩ ⟨σ_{A \ {a, b}}⟩` for every finite
  `A` and `a ∈ A` (no parity hypothesis), and `newman_gaussian_upper_insert` with `a` split off.
* `gaussianPairingBound` and `expectationJ_le_gaussianPairingBound`: iterated, `⟨σ_A⟩` is at most
  the sum over Wick pairings of products of two-point functions. This applies in particular to
  the six-point functions `⟨σ_{ux₂ ∆ vw ∆ v'w'}⟩` of #117's diagram.
* Explicit corollaries for distinct sites: `expectationJ_four_le_wickPairing4` (three pairings)
  and `expectationJ_six_le_wickPairing6` (fifteen pairings, written `Σ_j G₁ⱼ · (three pairings)`).

## B–C. #117's lattice diagram Prop at `K(k) = C(k+1)` is false (formal core)

* `threeVertexDiagram_diag_ge`: on the diagonal `v = v'`, the single term `w = w' = z = u` of #117's
  `threeVertexDiagram` gives `D₃(x₁, x₂; u, v, v) ≥ G(x₁,u) G(u,x₂)` for **every** `v`.
* `card_mul_le_sum_threeVertexDiagram`: hence
  `Σ_{v,v' ∈ T} D₃ D₃ ≥ |T| · G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)` for every target set `T`.
* `pow_le_card_ivAnnulus`: `|A_k(x)| ≥ 4^{4k}` for `x` with `|xᵢ| + 2·4ᵏ ≤ n`.
* `InfVol4ThreeVertexDiagramBound.card_ivAnnulus_le` and `.pow_le`: #117's
  `InfVol4ThreeVertexDiagramBound L S K` forces `K k ≥ |A_k(u)| ≥ 4^{4k}` at every chosen scale
  wherever the four two-point functions at `u` are positive; `not_infVol4ThreeVertexDiagramBound`
  is the contrapositive. So no `K k = o(4^{4k})`, in particular not `K k = C(k+1)`, can hold.

The remaining hypothesis in the infinite-volume refutation is positivity of the four two-point
functions at the witness `u` on the box graph at `β_c(4)`; it is standard (a path current, or
GKS) but is not yet a lemma in the tree, so it is stated as an explicit hypothesis.

The root cause is #117's `doubleCurrentEventSum_twoConn_le`, which switches `vw` and `v'w'` into
the same current and so cancels `v` against `v'` on the diagonal. That lemma is true; it is the
three-vertex Prop built on it that is too strong. This file does **not** patch #117 (the
replacement waits on P35-C6a's wide-annulus route).

## References

- C. M. Newman, *Gaussian correlation inequalities for ferromagnets*, Z. Wahrsch. Verw. Gebiete 33
  (1975), 75–93.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48 (random currents, switching lemma).
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Sharpness.FluxEdgeCopy

/-! ## A. Newman's Gaussian upper bound on finite graphs -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Handshaking on the cluster of a source.** If `∂n = A` and `a ∈ A`, then `a` is joined in
`n` to some other source `b ∈ A \ {a}`: the odd-degree vertices of the component of `a` are an
even set containing `a`. -/
theorem exists_currentConnected_of_sources (p : ↥G.edgeFinset → ℕ) {A : Finset V}
    (hp : Sharpness.sources G (ofEdgeFun G p) = A) {a : V} (ha : a ∈ A) :
    ∃ b ∈ A.erase a, CurrentConnected G (ofEdgeFun G p) a b := by
  classical
  have hsrc : RandomCurrent.sources (endsM G p) univ = A := by
    rw [sources_eq, profileFlux_univ]; exact hp
  set C := RandomCurrent.compOddVertices (endsM G p) univ a with hC
  have haC : a ∈ C := by
    rw [hC, RandomCurrent.mem_compOddVertices]
    refine ⟨Relation.ReflTransGen.refl, ?_⟩
    rw [← RandomCurrent.mem_sources, hsrc]; exact ha
  have hev : Even C.card := RandomCurrent.even_compOddVertices (endsM G p) univ
    (fun i _ => endsM_not_isDiag G p i) a
  have h1 : 1 < C.card := by
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨a, haC⟩
    rcases hev with ⟨r, hr⟩; omega
  obtain ⟨b, hbC, hba⟩ := Finset.exists_mem_ne h1 a
  rw [hC, RandomCurrent.mem_compOddVertices] at hbC
  have hbA : b ∈ A := by rw [← hsrc, RandomCurrent.mem_sources]; exact hbC.2
  exact ⟨b, Finset.mem_erase.mpr ⟨hba, hbA⟩, (connK_univ_iff G p a b).mp hbC.1⟩

/-- The same partner `b` is joined to `a` in any superposition `n₁ + n₂` with `∂n₁ = A`. -/
theorem exists_currentConnected_add_of_sources (p q : ↥G.edgeFinset → ℕ) {A : Finset V}
    (hp : Sharpness.sources G (ofEdgeFun G p) = A) {a : V} (ha : a ∈ A) :
    ∃ b ∈ A.erase a,
      CurrentConnected G (fun e => ofEdgeFun G p e + ofEdgeFun G q e) a b := by
  obtain ⟨b, hb, hconn⟩ := exists_currentConnected_of_sources G p hp ha
  have hle : currentSubgraph G (ofEdgeFun G p) ≤
      currentSubgraph G (fun e => ofEdgeFun G p e + ofEdgeFun G q e) :=
    fun x y hxy => ⟨hxy.1, le_trans hxy.2 (Nat.le_add_right _ _)⟩
  exact ⟨b, hb, hconn.mono hle⟩

open Classical in
private lemma doubleCurrentEventSum_true_eq_mul (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    doubleCurrentEventSum G β J A B (fun _ => True) =
      currentSum G β J A * currentSum G β J B := by
  rw [← sourcePairSum_eq_mul]
  unfold doubleCurrentEventSum sourcePairSum
  refine tsum_congr fun pq => ?_
  simp

open Classical in
/-- **Switching identity used by Newman's bound:**
`Z^{A,∅}[a ↔ b] = Z(A ∆ ab) · Z(ab)`. -/
theorem doubleCurrentEventSum_conn_eq_mul (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (a b : V) :
    doubleCurrentEventSum G β J A ∅ (fun m => CurrentConnected G m a b) =
      currentSum G β J (A ∆ pairSrc a b) * currentSum G β J (pairSrc a b) := by
  rw [← doubleCurrentEventSum_true_eq_mul,
    doubleCurrentEventSum_switch_pairSrc G β J A a b (fun _ => True)]
  exact doubleCurrentEventSum_congr_ts G β J A ∅ fun m => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

open Classical in
/-- **Newman's bound, current form.** For every finite ferromagnetic graph, every source set `A`
and every `a ∈ A`:
`Z(A) · Z(∅) ≤ Σ_{b ∈ A \ {a}} Z(A ∆ ab) · Z(ab)`. -/
theorem currentSum_mul_empty_le_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) {a : V} (ha : a ∈ A) :
    currentSum G β J A * currentSum G β J ∅ ≤
      ∑ b ∈ A.erase a, currentSum G β J (A ∆ pairSrc a b) * currentSum G β J (pairSrc a b) := by
  simp_rw [← doubleCurrentEventSum_conn_eq_mul, ← doubleCurrentEventSum_true_eq_mul]
  unfold doubleCurrentEventSum
  rw [← Summable.tsum_finsetSum (f := fun b (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A
          then weight G β J (ofEdgeFun G pq.1) else 0) *
        (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
          then weight G β J (ofEdgeFun G pq.2) else 0) *
        (if (fun m => CurrentConnected G m a b)
            (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0))
    fun b _ => summable_doubleCurrentEvent G β J A ∅ (fun m => CurrentConnected G m a b)]
  refine Summable.tsum_le_tsum (fun pq => ?_)
    (summable_doubleCurrentEvent G β J A ∅ (fun _ => True))
    (summable_sum fun b _ => summable_doubleCurrentEvent G β J A ∅
      (fun m => CurrentConnected G m a b))
  beta_reduce
  have h2 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
      then weight G β J (ofEdgeFun G pq.2) else 0) := by
    split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl
  by_cases hp : Sharpness.sources G (ofEdgeFun G pq.1) = A
  · obtain ⟨b, hb, hconn⟩ := exists_currentConnected_add_of_sources G pq.1 pq.2 hp ha
    have h1 : 0 ≤ weight G β J (ofEdgeFun G pq.1) := weight_nonneg_of_ferro G hβ hJ _
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A
          then weight G β J (ofEdgeFun G pq.1) else 0) *
        (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
          then weight G β J (ofEdgeFun G pq.2) else 0) *
        (if CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) a b
          then 1 else 0)) (fun b _ => ?_) hb)
    · simp [hconn]
    · exact mul_nonneg (mul_nonneg (by simp only [hp, ↓reduceIte]; exact h1) h2)
        (by split_ifs <;> norm_num)
  · simp [hp]

/-- **Newman's Gaussian upper bound (1975).** On every finite graph with ferromagnetic couplings
`J ≥ 0` and `β ≥ 0`, for every finite set `A` of sites and every `a ∈ A`,
`⟨σ_A⟩ ≤ Σ_{b ∈ A \ {a}} ⟨σ_a σ_b⟩ ⟨σ_{A \ {a, b}}⟩`.
No parity hypothesis is needed (for odd `|A|` both sides are handled by the same argument). -/
theorem newman_gaussian_upper {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) {a : V} (ha : a ∈ A) :
    expectationJ G β J A ≤
      ∑ b ∈ A.erase a, twoPt G β J a b * expectationJ G β J ((A.erase a).erase b) := by
  have hZ := currentSum_empty_pos G β J
  have hkey := currentSum_mul_empty_le_sum G hβ hJ A ha
  have hset : ∀ b ∈ A.erase a, A ∆ pairSrc a b = (A.erase a).erase b := by
    intro b hb
    have hba := Finset.ne_of_mem_erase hb
    have hbA := Finset.mem_of_mem_erase hb
    rw [pairSrc_of_ne (Ne.symm hba)]
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [Finset.mem_symmDiff, ha, Ne.symm hba]
    · by_cases hxb : x = b
      · subst hxb; simp [Finset.mem_symmDiff, hbA, hba]
      · simp [Finset.mem_symmDiff, hxa, hxb]
  rw [current_representation]
  have hrhs : ∑ b ∈ A.erase a, twoPt G β J a b * expectationJ G β J ((A.erase a).erase b) =
      (∑ b ∈ A.erase a, currentSum G β J (A ∆ pairSrc a b) * currentSum G β J (pairSrc a b)) /
        (currentSum G β J ∅ * currentSum G β J ∅) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    unfold twoPt
    rw [current_representation, current_representation, hset b hb]
    field_simp
  rw [hrhs, div_le_div_iff₀ hZ (mul_pos hZ hZ)]
  nlinarith [hkey]

/-- Newman's bound with the first site split off: for `a ∉ A`,
`⟨σ_{a} σ_A⟩ ≤ Σ_{b ∈ A} ⟨σ_a σ_b⟩ ⟨σ_{A \ {b}}⟩`. -/
theorem newman_gaussian_upper_insert {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {a : V} {A : Finset V} (ha : a ∉ A) :
    expectationJ G β J (insert a A) ≤
      ∑ b ∈ A, twoPt G β J a b * expectationJ G β J (A.erase b) := by
  have h := newman_gaussian_upper G hβ hJ (insert a A) (Finset.mem_insert_self a A)
  rwa [Finset.erase_insert ha] at h

/-- The iterated Gaussian (Wick-pairing) upper bound `P(A)`: pair a chosen site `a ∈ A` with each
`b ∈ A \ {a}` and recurse, `P(∅) = 1`, `P(A) = Σ_b ⟨σ_a σ_b⟩ P(A \ {a, b})`. For `|A| = 2n` it is
a sum over all `(2n-1)!!` perfect pairings of `A`; for odd `|A|` it is `0`. -/
noncomputable def gaussianPairingBound (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  if h : A.Nonempty then
    ∑ b ∈ (A.erase h.choose).attach,
      twoPt G β J h.choose b * gaussianPairingBound β J ((A.erase h.choose).erase b)
  else 1
termination_by A.card
decreasing_by
  have ha := h.choose_spec
  have hb := b.2
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
  have := Finset.card_pos.mpr h
  omega

lemma gaussianPairingBound_empty (β : ℝ) (J : Sym2 V → ℝ) :
    gaussianPairingBound G β J ∅ = 1 := by
  rw [gaussianPairingBound]; simp

/-- **Newman's Gaussian upper bound, iterated:** `⟨σ_A⟩ ≤ P(A)`, the sum over Wick pairings of
products of two-point functions, for every finite set `A` on every finite ferromagnetic graph. -/
theorem expectationJ_le_gaussianPairingBound {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) :
    expectationJ G β J A ≤ gaussianPairingBound G β J A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases h : A.Nonempty
    · rw [gaussianPairingBound]
      simp only [h, ↓reduceDIte]
      rw [Finset.sum_attach (A.erase h.choose)
        (fun b => twoPt G β J h.choose b *
          gaussianPairingBound G β J ((A.erase h.choose).erase b))]
      refine (newman_gaussian_upper G hβ hJ A h.choose_spec).trans
        (Finset.sum_le_sum fun b hb => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (twoPt_nonneg_of_ferro G hβ hJ _ _)
      refine ih _ ?_ _ rfl
      rw [← hn, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem h.choose_spec]
      have := Finset.card_pos.mpr h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      rw [gaussianPairingBound_empty, expectationJ_empty]

lemma expectationJ_pair_eq_twoPt (β : ℝ) (J : Sym2 V → ℝ) {x y : V} (hxy : x ≠ y) :
    expectationJ G β J {x, y} = twoPt G β J x y := by
  unfold twoPt; rw [pairSrc_of_ne hxy]

/-- The three Wick pairings of four sites. -/
noncomputable def wickPairing4 (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ x₃ x₄ : V) : ℝ :=
  twoPt G β J x₁ x₂ * twoPt G β J x₃ x₄ + twoPt G β J x₁ x₃ * twoPt G β J x₂ x₄ +
    twoPt G β J x₁ x₄ * twoPt G β J x₂ x₃

/-- **Four-point corollary:** for distinct sites,
`⟨σ₁σ₂σ₃σ₄⟩ ≤ G₁₂G₃₄ + G₁₃G₂₄ + G₁₄G₂₃` (the three pairings). -/
theorem expectationJ_four_le_wickPairing4 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {x₁ x₂ x₃ x₄ : V}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄)
    (h34 : x₃ ≠ x₄) :
    expectationJ G β J {x₁, x₂, x₃, x₄} ≤ wickPairing4 G β J x₁ x₂ x₃ x₄ := by
  have hnot : x₁ ∉ ({x₂, x₃, x₄} : Finset V) := by simp [h12, h13, h14]
  refine (newman_gaussian_upper_insert G hβ hJ hnot).trans (le_of_eq ?_)
  have hx2 : x₂ ∉ ({x₃, x₄} : Finset V) := by simp [h23, h24]
  have hx3 : x₃ ∉ ({x₄} : Finset V) := by simp [h34]
  rw [Finset.sum_insert hx2, Finset.sum_insert hx3, Finset.sum_singleton]
  have e2 : ({x₂, x₃, x₄} : Finset V).erase x₂ = {x₃, x₄} := Finset.erase_insert hx2
  have e3 : ({x₂, x₃, x₄} : Finset V).erase x₃ = {x₂, x₄} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp_all [Ne.symm h34]
  have e4 : ({x₂, x₃, x₄} : Finset V).erase x₄ = {x₂, x₃} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp_all
  rw [e2, e3, e4, expectationJ_pair_eq_twoPt G β J h34, expectationJ_pair_eq_twoPt G β J h24,
    expectationJ_pair_eq_twoPt G β J h23]
  unfold wickPairing4
  ring

/-- **Six-point corollary:** for six distinct sites, `⟨σ₁ ⋯ σ₆⟩` is at most the sum of the `15`
Wick pairings, written as `Σ_{j=2}^{6} G₁ⱼ · (three pairings of the other four)`. -/
theorem expectationJ_six_le_wickPairing6 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {x₁ x₂ x₃ x₄ x₅ x₆ : V}
    (h : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) :
    expectationJ G β J {x₁, x₂, x₃, x₄, x₅, x₆} ≤
      twoPt G β J x₁ x₂ * wickPairing4 G β J x₃ x₄ x₅ x₆ +
      twoPt G β J x₁ x₃ * wickPairing4 G β J x₂ x₄ x₅ x₆ +
      twoPt G β J x₁ x₄ * wickPairing4 G β J x₂ x₃ x₅ x₆ +
      twoPt G β J x₁ x₅ * wickPairing4 G β J x₂ x₃ x₄ x₆ +
      twoPt G β J x₁ x₆ * wickPairing4 G β J x₂ x₃ x₄ x₅ := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ :=
    h
  have hnot : x₁ ∉ ({x₂, x₃, x₄, x₅, x₆} : Finset V) := by simp [h12, h13, h14, h15, h16]
  refine (newman_gaussian_upper_insert G hβ hJ hnot).trans ?_
  have n2 : x₂ ∉ ({x₃, x₄, x₅, x₆} : Finset V) := by simp [h23, h24, h25, h26]
  have n3 : x₃ ∉ ({x₄, x₅, x₆} : Finset V) := by simp [h34, h35, h36]
  have n4 : x₄ ∉ ({x₅, x₆} : Finset V) := by simp [h45, h46]
  have n5 : x₅ ∉ ({x₆} : Finset V) := by simp [h56]
  rw [Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_insert n4, Finset.sum_insert n5,
    Finset.sum_singleton]
  have e2 : ({x₂, x₃, x₄, x₅, x₆} : Finset V).erase x₂ = {x₃, x₄, x₅, x₆} :=
    Finset.erase_insert n2
  have e3 : ({x₂, x₃, x₄, x₅, x₆} : Finset V).erase x₃ = {x₂, x₄, x₅, x₆} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp_all [eq_comm]
  have e4 : ({x₂, x₃, x₄, x₅, x₆} : Finset V).erase x₄ = {x₂, x₃, x₅, x₆} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp_all [eq_comm]
  have e5 : ({x₂, x₃, x₄, x₅, x₆} : Finset V).erase x₅ = {x₂, x₃, x₄, x₆} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp_all [eq_comm]
  have e6 : ({x₂, x₃, x₄, x₅, x₆} : Finset V).erase x₆ = {x₂, x₃, x₄, x₅} := by
    ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> simp_all [eq_comm]
  rw [e2, e3, e4, e5, e6]
  have g := fun {a b} => twoPt_nonneg_of_ferro G hβ hJ (x := a) (y := b)
  have b2 := expectationJ_four_le_wickPairing4 G hβ hJ h34 h35 h36 h45 h46 h56
  have b3 := expectationJ_four_le_wickPairing4 G hβ hJ h24 h25 h26 h45 h46 h56
  have b4 := expectationJ_four_le_wickPairing4 G hβ hJ h23 h25 h26 h35 h36 h56
  have b5 := expectationJ_four_le_wickPairing4 G hβ hJ h23 h24 h26 h34 h36 h46
  have b6 := expectationJ_four_le_wickPairing4 G hβ hJ h23 h24 h25 h34 h35 h45
  linarith [mul_le_mul_of_nonneg_left b2 (g (a := x₁) (b := x₂)),
    mul_le_mul_of_nonneg_left b3 (g (a := x₁) (b := x₃)),
    mul_le_mul_of_nonneg_left b4 (g (a := x₁) (b := x₄)),
    mul_le_mul_of_nonneg_left b5 (g (a := x₁) (b := x₅)),
    mul_le_mul_of_nonneg_left b6 (g (a := x₁) (b := x₆))]

/-! ## B. The diagonal of #117's three-vertex diagram -/

private lemma expectationJ_nonneg_gu {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

lemma fourPt_self (β : ℝ) (J : Sym2 V → ℝ) (u : V) : fourPt G β J u u u u = 1 := by
  unfold fourPt quadSrc; rw [pairSrc_self, symmDiff_self]; exact expectationJ_empty G β J

/-- **Diagonal lower bound.** On the diagonal `v = v'`, the single term `w = w' = z = u` of
#117's three-vertex diagram already equals `G(x₁,u) G(u,x₂)`, whatever `v` is:
`D₃(x₁, x₂; u, v, v) ≥ G(x₁,u) G(u,x₂)`. -/
theorem threeVertexDiagram_diag_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ u v : V) :
    twoPt G β J x₁ u * twoPt G β J u x₂ ≤ threeVertexDiagram G β J x₁ x₂ u v v := by
  have hG := fun a b => twoPt_nonneg_of_ferro G hβ hJ (x := a) (y := b)
  have hE := expectationJ_nonneg_gu G hβ hJ
  have hz : ∀ w w' : V, 0 ≤ ∑ z : V, twoPt G β J x₁ z * twoPt G β J z w * twoPt G β J z w' *
      fourPt G β J w u w' z := fun w w' => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hG _ _) (hG _ _)) (hG _ _)) (hE _)
  have hterm : ∀ w w' : V, 0 ≤ (∑ z : V, twoPt G β J x₁ z * twoPt G β J z w *
      twoPt G β J z w' * fourPt G β J w u w' z) *
      (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v w') *
        expectationJ G β J (pairSrc v w ∆ pairSrc v w')) :=
    fun w w' => mul_nonneg (hz w w') (mul_nonneg (hE _) (hE _))
  unfold threeVertexDiagram
  calc twoPt G β J x₁ u * twoPt G β J u x₂
      = (twoPt G β J x₁ u * twoPt G β J u u * twoPt G β J u u * fourPt G β J u u u u) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v u ∆ pairSrc v u) *
            expectationJ G β J (pairSrc v u ∆ pairSrc v u)) := by
        rw [twoPt_self, fourPt_self, symmDiff_symmDiff_cancel_right, symmDiff_self]
        unfold twoPt
        rw [show (⊥ : Finset V) = ∅ from rfl, expectationJ_empty]
        ring
    _ ≤ (∑ z : V, twoPt G β J x₁ z * twoPt G β J z u * twoPt G β J z u *
            fourPt G β J u u u z) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v u ∆ pairSrc v u) *
            expectationJ G β J (pairSrc v u ∆ pairSrc v u)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hE _) (hE _))
        exact Finset.single_le_sum (f := fun z => twoPt G β J x₁ z * twoPt G β J z u *
            twoPt G β J z u * fourPt G β J u u u z)
          (fun z _ => mul_nonneg (mul_nonneg (mul_nonneg (hG _ _) (hG _ _)) (hG _ _)) (hE _))
          (Finset.mem_univ u)
    _ ≤ ∑ w' : V, (∑ z : V, twoPt G β J x₁ z * twoPt G β J z u * twoPt G β J z w' *
            fourPt G β J u u w' z) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v u ∆ pairSrc v w') *
            expectationJ G β J (pairSrc v u ∆ pairSrc v w')) :=
        Finset.single_le_sum (f := fun w' => (∑ z : V, twoPt G β J x₁ z * twoPt G β J z u *
            twoPt G β J z w' * fourPt G β J u u w' z) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v u ∆ pairSrc v w') *
            expectationJ G β J (pairSrc v u ∆ pairSrc v w')))
          (fun w' _ => hterm u w') (Finset.mem_univ u)
    _ ≤ _ := Finset.single_le_sum (f := fun w => ∑ w' : V, (∑ z : V, twoPt G β J x₁ z *
            twoPt G β J z w * twoPt G β J z w' * fourPt G β J w u w' z) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v w') *
            expectationJ G β J (pairSrc v w ∆ pairSrc v w')))
          (fun w _ => Finset.sum_nonneg fun w' _ => hterm w w') (Finset.mem_univ u)

/-- **Diagonal lower bound for the box diagram sum.** For every finite set `T` of targets,
`Σ_{v,v' ∈ T} D₃(x₁,x₂;u,v,v') D₃(x₃,x₄;u,v,v') ≥ |T| · G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`.
So a bound `≤ K · ∏ G` forces `K ≥ |T|` wherever the four two-point functions are positive. -/
theorem card_mul_le_sum_threeVertexDiagram {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (T : Finset V) (x₁ x₂ x₃ x₄ u : V) :
    (T.card : ℝ) * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u *
        twoPt G β J u x₄) ≤
      ∑ v ∈ T, ∑ v' ∈ T, threeVertexDiagram G β J x₁ x₂ u v v' *
        threeVertexDiagram G β J x₃ x₄ u v v' := by
  have hG := fun a b => twoPt_nonneg_of_ferro G hβ hJ (x := a) (y := b)
  have hD := threeVertexDiagram_nonneg G hβ hJ
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun v' => threeVertexDiagram G β J x₁ x₂ u v v' *
    threeVertexDiagram G β J x₃ x₄ u v v') (fun v' _ => mul_nonneg (hD _ _ _ _ _) (hD _ _ _ _ _))
    hv)
  have h1 := threeVertexDiagram_diag_ge G hβ hJ x₁ x₂ u v
  have h2 := threeVertexDiagram_diag_ge G hβ hJ x₃ x₄ u v
  calc twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄
      = (twoPt G β J x₁ u * twoPt G β J u x₂) * (twoPt G β J x₃ u * twoPt G β J u x₄) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (hG _ _) (hG _ _)) (hD _ _ _ _ _)

end FiniteGraph

/-! ## C. Infinite volume: #117's lattice diagram Prop forces `K k ≥ |A_k(u)|` -/

section InfiniteVolume

/-- The shift `x + (4ᵏ + v₀, v₁, v₂, v₃)` used to count annulus points. -/
def ivAnnulusShift (x : Site 4) (k : ℕ) (v : Fin 4 → Fin (4 ^ k)) : Site 4 :=
  fun i => x i + (if i = 0 then ((4 ^ k : ℕ) : ℤ) else 0) + ((v i : ℕ) : ℤ)

lemma supDist_ivAnnulusShift (x : Site 4) (k : ℕ) (v : Fin 4 → Fin (4 ^ k)) :
    supDist x (ivAnnulusShift x k v) = 4 ^ k + (v 0 : ℕ) := by
  unfold supDist ivAnnulusShift
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have hv := (v i).2
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; omega
    · simp only [hi, ↓reduceIte]; omega
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i =>
      (x i + (if i = 0 then ((4 ^ k : ℕ) : ℤ) else 0) + ((v i : ℕ) : ℤ) - x i).natAbs)
      (Finset.mem_univ 0))
    simp only [↓reduceIte]; omega

/-- **Annulus count.** If every coordinate of `x` satisfies `|xᵢ| + 2·4ᵏ ≤ n`, then the box
annulus `A_k(x)` in `B_n` has at least `4^{4k}` points. -/
theorem pow_le_card_ivAnnulus {n : ℕ} {x : Site 4} {k : ℕ}
    (hx : ∀ i, (x i).natAbs + 2 * 4 ^ k ≤ n) :
    4 ^ (4 * k) ≤ (ivAnnulus n x k).card := by
  have hbox : ∀ v, ivAnnulusShift x k v ∈ boxFinset 4 n := by
    intro v
    rw [mem_boxFinset, mem_box]
    intro i
    have hv := (v i).2
    have := hx i
    unfold ivAnnulusShift
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; omega
    · simp only [hi, ↓reduceIte]; omega
  let φ : (Fin 4 → Fin (4 ^ k)) → {v // v ∈ boxFinset 4 n} := fun v => ⟨_, hbox v⟩
  have hinj : Function.Injective φ := by
    intro v w hvw
    funext i
    have h := congrArg (fun p : {v // v ∈ boxFinset 4 n} => p.1 i) hvw
    simp only [φ, ivAnnulusShift] at h
    exact Fin.ext (by omega)
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin 4 → Fin (4 ^ k))), φ v ∈ ivAnnulus n x k := by
    intro v _
    simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    rw [supDist_ivAnnulusShift]
    have hv := (v 0).2
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [pow_succ]; omega
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj.injOn
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm] using hcard

/-- **Refutation core (P35-C6b).** If #117's `InfVol4ThreeVertexDiagramBound L S K` holds, then
in the same eventual regime, for every chosen scale `k ∈ S R` and every `u` at which the four
two-point functions are positive, `K k ≥ |A_k(u)|`. Since `|A_k(u)| ≍ 4^{4k}` for `u` deep in the
box, no `K k = o(4^{4k})` (in particular not `K k = C(k+1)`) can satisfy the Prop. -/
theorem InfVol4ThreeVertexDiagramBound.card_ivAnnulus_le {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {K : ℕ → ℝ} (h : InfVol4ThreeVertexDiagramBound L S K) :
    ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
      ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
        (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
        ∀ u : {v // v ∈ boxFinset 4 n},
          0 < twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₂.1, h₂⟩ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₄.1, h₄⟩ →
          ((ivAnnulus n u.1 k).card : ℝ) ≤ K k := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk u hpos
  have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  have hlow := card_mul_le_sum_threeVertexDiagram (graphS 4 (boxFinset 4 n))
    betaC_four_pos.le hJ (ivAnnulus n u.1 k) ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u
  exact le_of_mul_le_mul_right (hlow.trans (hn h₁ h₂ h₃ h₄ k hk u)) hpos

/-- **Refutation, quantitative form.** Under #117's `InfVol4ThreeVertexDiagramBound L S K`, in
its eventual regime, every chosen scale `k ∈ S R` has `K k ≥ 4^{4k}` as soon as some `u` with
`|uᵢ| + 2·4ᵏ ≤ n` has positive two-point functions to the four points. So `K k = C(k+1)`, or any
`K k = o(4^{4k})`, is impossible for such configurations. -/
theorem InfVol4ThreeVertexDiagramBound.pow_le {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {K : ℕ → ℝ} (h : InfVol4ThreeVertexDiagramBound L S K) :
    ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
      ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
        (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
        ∀ u : {v // v ∈ boxFinset 4 n}, (∀ i, (u.1 i).natAbs + 2 * 4 ^ k ≤ n) →
          0 < twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₂.1, h₂⟩ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₄.1, h₄⟩ →
          (4 : ℝ) ^ (4 * k) ≤ K k := by
  filter_upwards [h.card_ivAnnulus_le] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk u hu hpos
  refine le_trans ?_ (hn h₁ h₂ h₃ h₄ k hk u hpos)
  exact_mod_cast pow_le_card_ivAnnulus hu

/-- **Refutation (P35-C6b).** #117's `InfVol4ThreeVertexDiagramBound L S K` is false as soon as,
frequently in `R`, some separated quadruple has, frequently in `n`, a chosen scale `k ∈ S R` and
a site `u` with positive two-point functions to the four points and `|A_k(u)| > K k`. -/
theorem not_infVol4ThreeVertexDiagramBound {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {K : ℕ → ℝ}
    (hbad : ∃ᶠ R in atTop, ∃ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 ∧
      ∃ᶠ n : ℕ in atTop, ∃ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
        (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∃ k ∈ S R,
        ∃ u : {v // v ∈ boxFinset 4 n},
          0 < twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₂.1, h₂⟩ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₄.1, h₄⟩ ∧
          K k < ((ivAnnulus n u.1 k).card : ℝ)) :
    ¬ InfVol4ThreeVertexDiagramBound L S K := by
  intro h
  obtain ⟨R, ⟨x₁, x₂, x₃, x₄, hsep, hfreq⟩, hRe⟩ :=
    (hbad.and_eventually h.card_ivAnnulus_le).exists
  obtain ⟨n, ⟨h₁, h₂, h₃, h₄, k, hk, u, hpos, hlt⟩, hne⟩ :=
    (hfreq.and_eventually (hRe x₁ x₂ x₃ x₄ hsep)).exists
  exact absurd (hne h₁ h₂ h₃ h₄ k hk u hpos) (not_le.mpr hlt)

end InfiniteVolume

end Triviality
end Ising
end StatMech
