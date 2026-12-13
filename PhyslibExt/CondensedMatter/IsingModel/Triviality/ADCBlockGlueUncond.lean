/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBoxMixingProductReduction
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.ClusterLowerBound

/-!
# Unconditional block glue on wide annuli (P35-C8c)

#122 (`ADCWideAnnulusChain`) left the one-sided block glue `InfVol4BlockGlue` as a named Prop:
re-rooted at `u`, the weight of "a crossing cluster of the shell-restricted `n₁ + n₁'` and one
of the shell-restricted `n₂ + n₂'` meet in a block annulus, but no block annulus meets
`C₁ ∩ C₂`" must be `o(1)` times `Z[#(C₁ ∩ C₂)]`, summed over the chosen blocks. This file proves
it with **no hypothesis** on the geometric blocks with `m ≥ 4`.

## 1. A disjoint crossing costs `⟨σ_a σ_b⟩²` (finite graphs, proved)

`wInt_pairW_disjointCrossing_le`: for a ferromagnetic finite graph, a double current `(n, n')`
with sources `({x, y}, ∅)` and `a ≠ b`,

  `Z^{xy,∅}[x ↔ u, a ↔ b, a ↮ x] ≤ ⟨σ_a σ_b⟩² · Z^{xy,∅}[x ↔ u]`   (connections in `n + n'`).

Proof: split on the set `S` of vertices not connected to `x` (`a, b ∈ S`, `x, y ∉ S`). The
current does not cross `∂S`, so the pair factorizes into an inside pair (coupling restricted to
`S`, sourceless) and an outside context (`gatedSourcePairSum_factor`, from `ClusterLowerBound`).
Switching the inside pair (`gatedSourcePairSum_switching`) turns `a ↔ b` into the sources
`({a, b}, {a, b})`, so the inside factor is `⟨σ_a σ_b⟩_S² Z_S(∅)²`, and Griffiths' second
inequality (`expectationJ_couplingIn_le`) replaces `⟨σ_a σ_b⟩_S` by `⟨σ_a σ_b⟩`.

The re-rooted four-current weight is a product of the two double currents, each conditioned on
its own `xᵢ ↔ u`, so the same bound holds for `Z_u` (`wInt_reRootedWeight_crossing₁_le`,
`..._crossing₂_le`). No switching of the four-current weight (#125) is needed.

## 2. Shell failure is a disjoint crossing (proved)

If the wide shell event `E^w_j(u)` holds (some `v` in a block annulus lies on a crossing
cluster of both shell-restricted sums) but no block annulus meets `C₁ ∩ C₂`, then `v ∉ C₁` or
`v ∉ C₂`. In the first case the crossing cluster of `v` joins a point `a` of the inner sphere
`‖a - u‖_∞ = r₁` to a point `b` of the outer sphere `‖b - u‖_∞ = r₂ - 1` in `n₁ + n₁'`, and
`a ↮ x₁` (`wideShell_notHit_crossing`). A union bound over `(a, b)` gives

  `Z_u[E^w_j ∧ no block hit] ≤ 2 · #S_{r₁} · #S_{r₂-1} · max ⟨σ_a σ_b⟩² · Z_u[1]`.

## 3. The 4D infrared bound (proved, #25)

`ising4d_critical_box_pointwise_ir` gives `⟨σ_a σ_b⟩_{B_n} ≤ C / ‖a - b‖_∞²` uniformly in `n`, and
`‖a - b‖_∞ ≥ r₂ - 1 - r₁`. Spheres have `#S_r ≤ 8 (2r + 1)³`. On block `j` the shell is
`[r₁, r₂) = [4^{m^{2j}}, 4^{m^{2j+1}})`, so `r₂ = r₁^m ≥ r₁⁴` for `m ≥ 4`, and the per-block
factor is `≤ K C² r₁³ r₂³ / r₂⁴ ≤ K C² / r₁` (`ivGeo_glueFactor_le`).

## 4. Sum over blocks (proved)

`r₁ = 4^{m^{2j}} ≥ 4^j`, so for blocks `j ≥ t` the sum is `≤ 2 K C² 2^{-t}`; on #122's index set
and on #125's trimmed one `t = ⌊J/2⌋ → ∞`. So `InfVol4BlockGlue` holds with an explicit `γ → 0`
(`infVol4BlockGlue_geo`), and the glue hypothesis drops out of the #122 and #125 headlines
(`adc_4d_infinite_volume_block_wick_of_wideAnnuli_uncondGlue`,
`adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue`).

## Scope

`m ≥ 4` is used: at `m = 3` the per-block factor `r₁³ r₂³ / r₂⁴ = r₁³ / r₁³` does not decay. The
remaining Props of the #125 headline (wide moment ratio on good points, bad-source weight,
single-current box mixing, buffer weight) are untouched.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §§5–6.
- M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of
  Ising-type models is sharp*, J. Stat. Phys. 47 (1987), 343–374 (cluster factorization).
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Finite graphs: a disjoint crossing costs `⟨σ_a σ_b⟩²` -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Connection in a smaller current implies connection in a larger one. -/
lemma currentConnected_mono {n n' : Current V} (h : ∀ e, n e ≤ n' e) {x y : V}
    (hc : CurrentConnected G n x y) : CurrentConnected G n' x y := by
  have hle : currentSubgraph G n ≤ currentSubgraph G n' := fun _ _ hab =>
    ⟨hab.1, le_trans hab.2 (h _)⟩
  exact hc.mono hle

/-- A `pairW` integral of a sum event is a gated double-current sum. -/
lemma wInt_pairW_eq_gated (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] :
    wInt (pairW G β J A B) (fun p => if P (pairSum G p) then 1 else 0) =
      gatedSourcePairSum G β J A B P := by
  unfold wInt gatedSourcePairSum pairW
  refine tsum_congr fun p => ?_
  have h : pairSum G p = ofEdgeFun G (fun e => p.1 e + p.2 e) := ofEdgeFun_add G p.1 p.2
  beta_reduce
  rw [h]

open Classical in
/-- **One cluster shape.** For `S` with `x ∉ S`, `a ≠ b ∈ S` and sources `B ⊆ Sᶜ`, on the event
that the vertices not connected to `x` form `S` (and any fixed `Q`):
`Z^{B,∅}[C(x)ᶜ = S, Q, a ↔ b] ≤ ⟨σ_a σ_b⟩² Z^{B,∅}[C(x)ᶜ = S, Q]`. -/
lemma gated_notConn_conn_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    (S B : Finset V) (x a b : V) (hx : x ∉ S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hBS : B ⊆ Sᶜ) (Q : Prop) [Decidable Q] :
    gatedSourcePairSum G β J B ∅
        (fun m => (notConnComp G m x = S ∧ Q) ∧ CurrentConnected G m a b) ≤
      expectationJ G β J {a, b} ^ 2 *
        gatedSourcePairSum G β J B ∅ (fun m => notConnComp G m x = S ∧ Q) := by
  set P : Current V → Prop := fun m => notConnComp G m x = S ∧ Q with hPdef
  have H1 : ∀ m, P m → NoCrossing G m S := fun m hm => noCrossing_of_event G m S x hx hm.1
  have H2 : ∀ m m' : Current V,
      (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) → (P m ↔ P m') := by
    intro m m' heq
    constructor
    · rintro ⟨hm, hq⟩
      exact ⟨notConnComp_congr G m m' S x hx hm heq, hq⟩
    · rintro ⟨hm, hq⟩
      exact ⟨notConnComp_congr G m' m S x hx hm fun i hi hni => (heq i hi hni).symm, hq⟩
  have hA : ({a, b} : Finset V) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hE : (∅ : Finset V) ⊆ S := Finset.empty_subset _
  have hEc : (∅ : Finset V) ⊆ Sᶜ := Finset.empty_subset _
  have hJS : ∀ e, 0 ≤ couplingIn J S e := fun e => by
    unfold couplingIn; split <;> simp_all [hJ e]
  have hswitch := gatedSourcePairSum_switching G β J B hab P
  have h1 := gatedSourcePairSum_factor G β J S P H1 H2 ({a, b} : Finset V) B {a, b} ∅
    hA hBS hA hEc
  have h0 := gatedSourcePairSum_factor G β J S P H1 H2 ∅ B ∅ ∅ hE hBS hE hEc
  have e1 : ({a, b} : Finset V) ∆ ∅ = {a, b} := by ext z; simp [Finset.mem_symmDiff]
  have e2 : (∅ : Finset V) ∆ B = B := by ext z; simp [Finset.mem_symmDiff]
  have e3 : (∅ : Finset V) ∆ ∅ = ∅ := by ext z; simp
  rw [e1, symmDiff_comm] at h1
  rw [e2, e3] at h0
  change gatedSourcePairSum G β J B ∅ (fun m => P m ∧ CurrentConnected G m a b) ≤
    expectationJ G β J {a, b} ^ 2 * gatedSourcePairSum G β J B ∅ P
  rw [← hswitch, h1, h0]
  set C := ∑' bd, claim1Context G β J S P B ∅ bd
  have hC : 0 ≤ C := claim1Context_nonneg G β J hβ hJ S P B ∅
  have hcA := Ising.acr_eq15_insertion' G β (couplingIn J S) ({a, b} : Finset V)
  have heS := Ising.acr_expectationJ_nonneg G β (couplingIn J S) hβ hJS ({a, b} : Finset V)
  have hc0 := Ising.acr_currentSum_nonneg G β (couplingIn J S) hβ hJS ∅
  have hgriff := expectationJ_couplingIn_le G β J hβ hJ S {a, b}
  rw [hcA]
  set e := expectationJ G β (couplingIn J S) {a, b}
  set c0 := currentSum G β (couplingIn J S) ∅
  have hsq : e ^ 2 ≤ expectationJ G β J {a, b} ^ 2 := pow_le_pow_left₀ heS hgriff 2
  have hk : 0 ≤ c0 ^ 2 * C := mul_nonneg (sq_nonneg c0) hC
  calc e * c0 * (e * c0) * C = e ^ 2 * (c0 ^ 2 * C) := by ring
    _ ≤ expectationJ G β J {a, b} ^ 2 * (c0 ^ 2 * C) := mul_le_mul_of_nonneg_right hsq hk
    _ = expectationJ G β J {a, b} ^ 2 * (c0 * c0 * C) := by ring

lemma abs_le_of_nonneg_le {r C : ℝ} (h0 : 0 ≤ r) (h : r ≤ C) : |r| ≤ C := by
  rw [abs_of_nonneg h0]; exact h

open Classical in
/-- **Disjoint crossing (P35-C8c, step 1).** For `β, J ≥ 0`, a double current with sources
`({x, y}, ∅)` and `a ≠ b`, with connections in `n + n'`:
`Z^{xy,∅}[x ↔ u, a ↔ b, a ↮ x] ≤ ⟨σ_a σ_b⟩² · Z^{xy,∅}[x ↔ u]`. -/
theorem wInt_pairW_disjointCrossing_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β)
    (hJ : ∀ e, 0 ≤ J e) (x y u a b : V) (hab : a ≠ b) :
    wInt (pairW G β J (pairSrc x y) ∅) (fun p => if CurrentConnected G (pairSum G p) x u ∧
        (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) x a)
        then 1 else 0) ≤
      expectationJ G β J {a, b} ^ 2 *
        wInt (pairW G β J (pairSrc x y) ∅)
          (fun p => if CurrentConnected G (pairSum G p) x u then 1 else 0) := by
  set w := pairW G β J (pairSrc x y) ∅ with hwdef
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  have hw0 : ∀ p, 0 ≤ w p := pairW_nonneg G hβ hJ' _ _
  have hws : Summable w := summable_pairW G β J _ _
  let 𝒮 : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun S => a ∈ S ∧ b ∈ S ∧ x ∉ S ∧ pairSrc x y ⊆ Sᶜ
  let F : Finset V → _ → ℝ := fun S p =>
    if (notConnComp G (pairSum G p) x = S ∧ u ∉ S) ∧ CurrentConnected G (pairSum G p) a b
      then 1 else 0
  let F0 : Finset V → _ → ℝ := fun S p =>
    if notConnComp G (pairSum G p) x = S ∧ u ∉ S then 1 else 0
  have hF0 : ∀ S p, 0 ≤ F S p := fun S p => by simp only [F]; split_ifs <;> norm_num
  have hF1 : ∀ S p, F S p ≤ 1 := fun S p => by simp only [F]; split_ifs <;> norm_num
  have hG0 : ∀ S p, 0 ≤ F0 S p := fun S p => by simp only [F0]; split_ifs <;> norm_num
  have hG1 : ∀ S p, F0 S p ≤ 1 := fun S p => by simp only [F0]; split_ifs <;> norm_num
  have sF : ∀ S, Summable fun p => w p * F S p := fun S =>
    summable_mul_of_abs_le hws hw0 fun p => abs_le_of_nonneg_le (hF0 S p) (hF1 S p)
  have sG : ∀ S, Summable fun p => w p * F0 S p := fun S =>
    summable_mul_of_abs_le hws hw0 fun p => abs_le_of_nonneg_le (hG0 S p) (hG1 S p)
  have sSumF : Summable fun p => w p * ∑ S ∈ 𝒮, F S p :=
    summable_mul_of_abs_le hws hw0 (C := (𝒮.card : ℝ)) fun p => by
      refine abs_le_of_nonneg_le (Finset.sum_nonneg fun S _ => hF0 S p) ?_
      calc ∑ S ∈ 𝒮, F S p ≤ ∑ _S ∈ 𝒮, (1 : ℝ) := Finset.sum_le_sum fun S _ => hF1 S p
        _ = 𝒮.card := by simp
  have sSumG : Summable fun p => w p * ∑ S ∈ 𝒮, F0 S p :=
    summable_mul_of_abs_le hws hw0 (C := (𝒮.card : ℝ)) fun p => by
      refine abs_le_of_nonneg_le (Finset.sum_nonneg fun S _ => hG0 S p) ?_
      calc ∑ S ∈ 𝒮, F0 S p ≤ ∑ _S ∈ 𝒮, (1 : ℝ) := Finset.sum_le_sum fun S _ => hG1 S p
        _ = 𝒮.card := by simp
  have sL : Summable fun p => w p * (if CurrentConnected G (pairSum G p) x u ∧
      (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) x a)
      then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _
  have sR : Summable fun p => w p *
      (if CurrentConnected G (pairSum G p) x u then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _
  -- (i) the event is covered by the cluster shapes in `𝒮`
  have hcover : ∀ p, w p * (if CurrentConnected G (pairSum G p) x u ∧
      (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) x a)
      then (1 : ℝ) else 0) ≤ w p * ∑ S ∈ 𝒮, F S p := by
    intro p
    by_cases hwp : w p = 0
    · simp [hwp]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 p)
    split_ifs with hev
    · obtain ⟨hxu, hab', hxa⟩ := hev
      set m := pairSum G p
      set S0 := notConnComp G m x
      have hsrc : Sharpness.sources G (ofEdgeFun G p.1) = pairSrc x y := by
        by_contra hne
        apply hwp
        simp [hwdef, pairW, hne]
      have hxy : CurrentConnected G m x y := currentConnected_of_sources_pairSrc G p.1 p.2 hsrc
      have hxb : ¬ CurrentConnected G m x b := fun h =>
        hxa (CurrentConnected.trans G h (CurrentConnected.symm G hab'))
      have hS0 : S0 ∈ 𝒮 := by
        simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and, S0, mem_notConnComp]
        refine ⟨hxa, hxb, fun h => h (CurrentConnected.refl G m x), fun z hz => ?_⟩
        rw [Finset.mem_compl, mem_notConnComp, not_not]
        simp only [pairSrc, Finset.mem_symmDiff, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact CurrentConnected.refl G m z
        · exact hxy
      have hu : u ∉ S0 := by
        simp only [S0, mem_notConnComp, not_not]
        exact hxu
      have hF : F S0 p = 1 := by
        simp only [F]
        split_ifs with hc
        · rfl
        · exact absurd ⟨⟨rfl, hu⟩, hab'⟩ hc
      calc (1 : ℝ) = F S0 p := hF.symm
        _ ≤ ∑ S ∈ 𝒮, F S p := Finset.single_le_sum (fun S _ => hF0 S p) hS0
    · exact Finset.sum_nonneg fun S _ => hF0 S p
  -- (ii) the shapes are disjoint and each implies `x ↔ u`
  have hpack : ∀ p, w p * ∑ S ∈ 𝒮, F0 S p ≤
      w p * (if CurrentConnected G (pairSum G p) x u then (1 : ℝ) else 0) := by
    intro p
    refine mul_le_mul_of_nonneg_left ?_ (hw0 p)
    set S0 := notConnComp G (pairSum G p) x
    have hzero : ∀ S ∈ 𝒮, S ≠ S0 → F0 S p = 0 := fun S _ hS => by
      simp only [F0]
      split_ifs with hc
      · exact absurd hc.1.symm hS
      · rfl
    by_cases hS0 : S0 ∈ 𝒮
    · rw [Finset.sum_eq_single_of_mem S0 hS0 hzero]
      simp only [F0]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (by simpa [S0, mem_notConnComp] using h1.2) h2
      · exact zero_le_one
      · exact le_rfl
    · rw [Finset.sum_eq_zero fun S hS => hzero S hS fun h => hS0 (h ▸ hS)]
      split_ifs <;> norm_num
  -- (iii) assemble
  calc wInt w (fun p => if CurrentConnected G (pairSum G p) x u ∧
        (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) x a)
        then 1 else 0)
      ≤ wInt w (fun p => ∑ S ∈ 𝒮, F S p) := Summable.tsum_le_tsum hcover sL sSumF
    _ = ∑ S ∈ 𝒮, wInt w (F S) := wInt_finsetSum 𝒮 F fun S _ => sF S
    _ ≤ ∑ S ∈ 𝒮, expectationJ G β J {a, b} ^ 2 * wInt w (F0 S) := by
      refine Finset.sum_le_sum fun S hS => ?_
      simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨haS, hbS, hxS, hsS⟩ := hS
      have e1 : wInt w (F S) = gatedSourcePairSum G β J (pairSrc x y) ∅
          (fun m => (notConnComp G m x = S ∧ u ∉ S) ∧ CurrentConnected G m a b) :=
        wInt_pairW_eq_gated G β J _ _
          (fun m => (notConnComp G m x = S ∧ u ∉ S) ∧ CurrentConnected G m a b)
      have e2 : wInt w (F0 S) = gatedSourcePairSum G β J (pairSrc x y) ∅
          (fun m => notConnComp G m x = S ∧ u ∉ S) :=
        wInt_pairW_eq_gated G β J _ _ (fun m => notConnComp G m x = S ∧ u ∉ S)
      rw [e1, e2]
      exact gated_notConn_conn_le G β J hβ hJ S (pairSrc x y) x a b hxS haS hbS hab hsS _
    _ = expectationJ G β J {a, b} ^ 2 * wInt w (fun p => ∑ S ∈ 𝒮, F0 S p) := by
      rw [← Finset.mul_sum, wInt_finsetSum 𝒮 F0 fun S _ => sG S]
    _ ≤ expectationJ G β J {a, b} ^ 2 *
        wInt w (fun p => if CurrentConnected G (pairSum G p) x u then 1 else 0) :=
      mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hpack sSumG sR) (sq_nonneg _)

open Classical in
/-- The re-rooted weight integral of an event of the first pair factorizes:
`Z_u[h(n₁, n₁')] = Z^{A₁,∅}[x₁ ↔ u, h] · Z^{A₂,∅}[x₃ ↔ u]`. -/
lemma wInt_reRootedWeight_left (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    (A₁ A₂ : Finset V) (x₁ x₃ u : V) (h : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ)
    (hh : ∀ p, |h p| ≤ 1) :
    wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u) (fun q => h q.1) =
      wInt (pairW G β J A₁ ∅)
          (fun p => (if CurrentConnected G (pairSum G p) x₁ u then 1 else 0) * h p) *
        wInt (pairW G β J A₂ ∅)
          (fun p => if CurrentConnected G (pairSum G p) x₃ u then 1 else 0) := by
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  rw [← wInt_prodW_mul (summable_pairW G β J A₁ ∅) (summable_pairW G β J A₂ ∅)
    (pairW_nonneg G hβ hJ' _ _) (pairW_nonneg G hβ hJ' _ _) (C := 1) (D := 1)
    (fun p => (abs_mul_le_of_le (abs_ite_one_zero_le _) (hh p)).trans (by norm_num))
    fun _ => abs_ite_one_zero_le _]
  unfold wInt pairSum
  refine tsum_congr fun q => ?_
  simp only [reRootedWeight, ← fourCurrentWeight_eq_prodW, ite_and_eq_mul]
  ring

open Classical in
/-- The same for an event of the second pair. -/
lemma wInt_reRootedWeight_right (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    (A₁ A₂ : Finset V) (x₁ x₃ u : V) (h : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ)
    (hh : ∀ p, |h p| ≤ 1) :
    wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u) (fun q => h q.2) =
      wInt (pairW G β J A₁ ∅) (fun p => if CurrentConnected G (pairSum G p) x₁ u then 1 else 0) *
        wInt (pairW G β J A₂ ∅)
          (fun p => (if CurrentConnected G (pairSum G p) x₃ u then 1 else 0) * h p) := by
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  rw [← wInt_prodW_mul (summable_pairW G β J A₁ ∅) (summable_pairW G β J A₂ ∅)
    (pairW_nonneg G hβ hJ' _ _) (pairW_nonneg G hβ hJ' _ _) (C := 1) (D := 1)
    (fun _ => abs_ite_one_zero_le _)
    fun p => (abs_mul_le_of_le (abs_ite_one_zero_le _) (hh p)).trans (by norm_num)]
  unfold wInt pairSum
  refine tsum_congr fun q => ?_
  simp only [reRootedWeight, ← fourCurrentWeight_eq_prodW, ite_and_eq_mul]
  ring

open Classical in
/-- **Disjoint crossing of the first pair, re-rooted at `u`:**
`Z_u[a ↔ b, a ↮ x₁ in n₁ + n₁'] ≤ ⟨σ_a σ_b⟩² · Z_u[1]`. -/
theorem wInt_reRootedWeight_crossing₁_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β)
    (hJ : ∀ e, 0 ≤ J e) (x₁ x₂ x₃ x₄ u a b : V) (hab : a ≠ b) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => if CurrentConnected G (pairSum G q.1) a b ∧
          ¬ CurrentConnected G (pairSum G q.1) x₁ a then 1 else 0) ≤
      expectationJ G β J {a, b} ^ 2 *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun _ => 1) := by
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  rw [wInt_reRootedWeight_left G β J hβ hJ _ _ x₁ x₃ u
      (fun p => if CurrentConnected G (pairSum G p) a b ∧
        ¬ CurrentConnected G (pairSum G p) x₁ a then 1 else 0) fun _ => abs_ite_one_zero_le _,
    wInt_reRootedWeight_left G β J hβ hJ _ _ x₁ x₃ u (fun _ => 1) fun _ => by norm_num]
  simp only [mul_one]
  simp_rw [← ite_and_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (wInt_pairW_disjointCrossing_le G β J hβ hJ x₁ x₂ u a b hab)
    (wInt_nonneg (pairW_nonneg G hβ hJ' _ _) fun _ => by split_ifs <;> norm_num)

open Classical in
/-- **Disjoint crossing of the second pair, re-rooted at `u`:**
`Z_u[a ↔ b, a ↮ x₃ in n₂ + n₂'] ≤ ⟨σ_a σ_b⟩² · Z_u[1]`. -/
theorem wInt_reRootedWeight_crossing₂_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β)
    (hJ : ∀ e, 0 ≤ J e) (x₁ x₂ x₃ x₄ u a b : V) (hab : a ≠ b) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => if CurrentConnected G (pairSum G q.2) a b ∧
          ¬ CurrentConnected G (pairSum G q.2) x₃ a then 1 else 0) ≤
      expectationJ G β J {a, b} ^ 2 *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun _ => 1) := by
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  rw [wInt_reRootedWeight_right G β J hβ hJ _ _ x₁ x₃ u
      (fun p => if CurrentConnected G (pairSum G p) a b ∧
        ¬ CurrentConnected G (pairSum G p) x₃ a then 1 else 0) fun _ => abs_ite_one_zero_le _,
    wInt_reRootedWeight_right G β J hβ hJ _ _ x₁ x₃ u (fun _ => 1) fun _ => by norm_num]
  simp only [mul_one]
  simp_rw [← ite_and_eq_mul]
  have h0 : 0 ≤ wInt (pairW G β J (pairSrc x₁ x₂) ∅)
      (fun p => if CurrentConnected G (pairSum G p) x₁ u then 1 else 0) :=
    wInt_nonneg (pairW_nonneg G hβ hJ' _ _) fun _ => by split_ifs <;> norm_num
  calc _ ≤ wInt (pairW G β J (pairSrc x₁ x₂) ∅)
        (fun p => if CurrentConnected G (pairSum G p) x₁ u then 1 else 0) *
        (expectationJ G β J {a, b} ^ 2 * wInt (pairW G β J (pairSrc x₃ x₄) ∅)
          (fun p => if CurrentConnected G (pairSum G p) x₃ u then 1 else 0)) :=
        mul_le_mul_of_nonneg_left
          (wInt_pairW_disjointCrossing_le G β J hβ hJ x₃ x₄ u a b hab) h0
    _ = _ := by ring

end FiniteGraph

/-! ## B. Shell failure is a disjoint crossing -/

section Shell

/-- Sup-distance triangle inequality. -/
lemma supDist_le_add {d : ℕ} (x y z : Site d) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  have h : z i - x i = (y i - x i) + (z i - y i) := by ring
  rw [h]
  exact (Int.natAbs_add_le _ _).trans (add_le_add
    (Finset.le_sup (f := fun i => (y i - x i).natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := fun i => (z i - y i).natAbs) (Finset.mem_univ i)))

open Classical in
/-- The shell-restricted summed current is at most the full one (first pair). -/
lemma restrictConfig_sum₁_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Sym2 V → Prop) (q : FourCurrentConfig G) (e : Sym2 V) :
    ofEdgeFun G (restrictConfig G P q).1.1 e + ofEdgeFun G (restrictConfig G P q).1.2 e ≤
      pairSum G q.1 e := by
  change (sumData G (restrictConfig G P q)).1 e ≤ (sumData G q).1 e
  rw [sumData_restrictConfig]
  dsimp only
  split_ifs <;> omega

open Classical in
/-- The shell-restricted summed current is at most the full one (second pair). -/
lemma restrictConfig_sum₂_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Sym2 V → Prop) (q : FourCurrentConfig G) (e : Sym2 V) :
    ofEdgeFun G (restrictConfig G P q).2.1 e + ofEdgeFun G (restrictConfig G P q).2.2 e ≤
      pairSum G q.2 e := by
  change (sumData G (restrictConfig G P q)).2 e ≤ (sumData G q).2 e
  rw [sumData_restrictConfig]
  dsimp only
  split_ifs <;> omega

open Classical in
/-- **Shell failure ⇒ disjoint crossing (P35-C8c, step 2).** If some `v` of a block annulus lies
on a crossing cluster of both shell-restricted sums, but no block annulus meets `C₁ ∩ C₂`, then
for one pair `i` there are `a` on the inner sphere `‖a - u‖_∞ = r₁` and `b` on the outer sphere
`‖b - u‖_∞ = r₂ - 1` with `a ↔ b` and `a ↮ xᵢ` in the full sum `nᵢ + nᵢ'`. -/
theorem wideShell_notHit_crossing {n : ℕ} {x₁ x₃ u : {v // v ∈ boxFinset 4 n}}
    {b : ℕ → Finset ℕ} {j r₁ r₂ : ℕ} {q : FourCurrentConfig (graphS 4 (boxFinset 4 n))}
    (hEv : 0 < ivWideShellCount n u (b j) r₁ r₂ q)
    (hnot : ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) b j q) :
    ∃ a c : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧ supDist u.1 c.1 + 1 = r₂ ∧
      ((CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.1) a c ∧
          ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.1) x₁ a) ∨
        (CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.2) a c ∧
          ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.2) x₃ a)) := by
  set G := graphS 4 (boxFinset 4 n)
  unfold ivWideShellCount at hEv
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hEv)
  rw [Finset.mem_filter, Finset.mem_biUnion] at hv
  obtain ⟨⟨k, hk, hvk⟩, hc₁, hc₂⟩ := hv
  have hnv : ¬ (CurrentConnected G (pairSum G q.1) x₁ v ∧
      CurrentConnected G (pairSum G q.2) x₃ v) := fun h => hnot ⟨k, hk, v, hvk, h⟩
  obtain ⟨⟨a, ha, hva⟩, ⟨c, hc, hvc⟩⟩ := hc₁
  obtain ⟨⟨a', ha', hva'⟩, ⟨c', hc', hvc'⟩⟩ := hc₂
  have l₁ := fun {x y : {v // v ∈ boxFinset 4 n}} (h : CurrentConnected G _ x y) =>
    currentConnected_mono G (restrictConfig_sum₁_le G (ivShellEdge n u r₁ r₂) q) h
  have l₂ := fun {x y : {v // v ∈ boxFinset 4 n}} (h : CurrentConnected G _ x y) =>
    currentConnected_mono G (restrictConfig_sum₂_le G (ivShellEdge n u r₁ r₂) q) h
  by_cases h₁ : CurrentConnected G (pairSum G q.1) x₁ v
  · have h₂ : ¬ CurrentConnected G (pairSum G q.2) x₃ v := fun h => hnv ⟨h₁, h⟩
    have hva₂ := l₂ hva'
    have hvc₂ := l₂ hvc'
    exact ⟨a', c', ha', hc', Or.inr ⟨CurrentConnected.trans G (CurrentConnected.symm G hva₂) hvc₂,
      fun h => h₂ (CurrentConnected.trans G h (CurrentConnected.symm G hva₂))⟩⟩
  · have hva₁ := l₁ hva
    have hvc₁ := l₁ hvc
    exact ⟨a, c, ha, hc, Or.inl ⟨CurrentConnected.trans G (CurrentConnected.symm G hva₁) hvc₁,
      fun h => h₁ (CurrentConnected.trans G h (CurrentConnected.symm G hva₁))⟩⟩

end Shell

/-! ## C. Union bound, sphere counts and the 4D infrared bound -/

section Box

/-- `‖a - u‖_∞ ≤ r` iff `a - u ∈ B_r`. -/
lemma sub_mem_boxFinset_iff {u a : Site 4} {r : ℕ} :
    a - u ∈ boxFinset 4 r ↔ supDist u a ≤ r := by
  rw [mem_boxFinset]
  unfold supDist
  rw [Finset.sup_le_iff]
  simp only [box, Set.mem_ofPred_eq, Pi.sub_apply, Finset.mem_univ, true_imp_iff]

/-- `#{a ∈ B_n : ‖a - u‖_∞ = r} ≤ 8 (2r + 1)³`. -/
theorem card_supDist_sphere_le (n : ℕ) (u : Site 4) (r : ℕ) :
    ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u a.1 = r).card ≤ 8 * (2 * r + 1) ^ 3 := by
  classical
  set S := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter fun a => supDist u a.1 = r
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, supDist_eq_zero_iff] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    omega
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hsub : boxFinset 4 s ⊆ boxFinset 4 (s + 1) := boxFinset_mono (by omega)
    have hmap : S.card ≤ (boxFinset 4 (s + 1) \ boxFinset 4 s).card := by
      refine Finset.card_le_card_of_injOn (fun a => a.1 - u) (fun a ha => ?_) ?_
      · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, sub_mem_boxFinset_iff]
        omega
      · intro a _ b _ h
        exact Subtype.ext (sub_left_injective h)
    rw [Finset.card_sdiff_of_subset hsub, boxFinset_card, boxFinset_card] at hmap
    have key : (2 * (s + 1) + 1) ^ 4 ≤ 8 * (2 * (s + 1) + 1) ^ 3 + (2 * s + 1) ^ 4 := by
      ring_nf; nlinarith [Nat.zero_le s, Nat.zero_le (s ^ 2), Nat.zero_le (s ^ 3)]
    omega

open Classical in
/-- **Union bound over the spheres (P35-C8c, step 2).** With `E` bounding `⟨σ_a σ_b⟩` on
inner × outer sphere pairs:
`Z_u[E^w_j ∧ no block hit] ≤ 2 · #S_{r₁} · #S'_{r₂} · E² · Z_u[1]`. -/
theorem wInt_wideShell_notHit_le (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (b : ℕ → ℕ → Finset ℕ) (rlo rhi : ℕ → ℕ → ℕ) (R j : ℕ) (hr : rlo R j + 1 < rhi R j)
    (E : ℝ)
    (hE : ∀ a c : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = rlo R j →
      supDist u.1 c.1 + 1 = rhi R j →
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) {a, c} ≤ E) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => if ivWideShellEv b rlo rhi R n x₁ x₃ u j q ∧
        ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q then 1 else 0) ≤
      2 * ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun a => supDist u.1 a.1 = rlo R j).card *
        ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun c => supDist u.1 c.1 + 1 = rhi R j).card : ℕ) : ℝ) * E ^ 2 *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  set β := Ising.betaC 4
  set J := unitEdgeCoupling G
  have hβ : 0 ≤ β := betaC_four_pos.le
  have hJ : ∀ e, 0 ≤ J e := unitEdgeCoupling_nonneg G
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  set w := ivRW n x₁ x₂ x₃ x₄ u
  have hw0 : ∀ q, 0 ≤ w q := reRootedWeight_nonneg G hβ hJ' _ _ _ _ _ _ u
  have hws : Summable w := summable_reRootedWeight G β J _ _ _ _ _ _ u
  set S₁ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun a => supDist u.1 a.1 = rlo R j
  set S₂ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun c => supDist u.1 c.1 + 1 = rhi R j
  let D₁ : {v // v ∈ boxFinset 4 n} × {v // v ∈ boxFinset 4 n} → FourCurrentConfig G → ℝ :=
    fun p q => if CurrentConnected G (pairSum G q.1) p.1 p.2 ∧
      ¬ CurrentConnected G (pairSum G q.1) x₁ p.1 then 1 else 0
  let D₂ : {v // v ∈ boxFinset 4 n} × {v // v ∈ boxFinset 4 n} → FourCurrentConfig G → ℝ :=
    fun p q => if CurrentConnected G (pairSum G q.2) p.1 p.2 ∧
      ¬ CurrentConnected G (pairSum G q.2) x₃ p.1 then 1 else 0
  have hD₁ : ∀ p q, 0 ≤ D₁ p q ∧ D₁ p q ≤ 1 := fun p q => by
    simp only [D₁]; split_ifs <;> norm_num
  have hD₂ : ∀ p q, 0 ≤ D₂ p q ∧ D₂ p q ≤ 1 := fun p q => by
    simp only [D₂]; split_ifs <;> norm_num
  have s₁ : ∀ p, Summable fun q => w q * D₁ p q := fun p =>
    summable_mul_of_abs_le hws hw0 fun q => abs_le_of_nonneg_le (hD₁ p q).1 (hD₁ p q).2
  have s₂ : ∀ p, Summable fun q => w q * D₂ p q := fun p =>
    summable_mul_of_abs_le hws hw0 fun q => abs_le_of_nonneg_le (hD₂ p q).1 (hD₂ p q).2
  have s₁₂ : ∀ p, Summable fun q => w q * (D₁ p q + D₂ p q) := fun p => by
    simp_rw [mul_add]; exact (s₁ p).add (s₂ p)
  have sSum : Summable fun q => w q * ∑ p ∈ S₁ ×ˢ S₂, (D₁ p q + D₂ p q) := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun p _ => s₁₂ p
  have sL : Summable fun q => w q * (if ivWideShellEv b rlo rhi R n x₁ x₃ u j q ∧
      ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _
  have hcover : ∀ q, (if ivWideShellEv b rlo rhi R n x₁ x₃ u j q ∧
      ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q then (1 : ℝ) else 0) ≤
      ∑ p ∈ S₁ ×ˢ S₂, (D₁ p q + D₂ p q) := by
    intro q
    have hnn : ∀ p ∈ S₁ ×ˢ S₂, 0 ≤ D₁ p q + D₂ p q := fun p _ =>
      add_nonneg (hD₁ p q).1 (hD₂ p q).1
    split_ifs with hev
    · obtain ⟨a, c, ha, hc, hor⟩ := wideShell_notHit_crossing (b := b R) hev.1 hev.2
      have hmem : (a, c) ∈ S₁ ×ˢ S₂ := by
        simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha, hc⟩
      have hone : 1 ≤ D₁ (a, c) q + D₂ (a, c) q := by
        rcases hor with h | h
        · have : D₁ (a, c) q = 1 := by
            simp only [D₁]; split_ifs with hc
            · rfl
            · exact absurd h hc
          linarith [(hD₂ (a, c) q).1]
        · have : D₂ (a, c) q = 1 := by
            simp only [D₂]; split_ifs with hc
            · rfl
            · exact absurd h hc
          linarith [(hD₁ (a, c) q).1]
      exact hone.trans (Finset.single_le_sum hnn hmem)
    · exact Finset.sum_nonneg hnn
  have hZ0 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  have hterm : ∀ p ∈ S₁ ×ˢ S₂,
      wInt w (fun q => D₁ p q + D₂ p q) ≤ 2 * E ^ 2 * wInt w (fun _ => 1) := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨ha, hc⟩ := hp
    have hne : p.1 ≠ p.2 := fun h => by rw [h] at ha; omega
    have he0 : 0 ≤ expectationJ G β J {p.1, p.2} :=
      Ising.acr_expectationJ_nonneg G β J hβ hJ _
    have hsq : expectationJ G β J {p.1, p.2} ^ 2 ≤ E ^ 2 :=
      pow_le_pow_left₀ he0 (hE p.1 p.2 ha hc) 2
    rw [wInt_add_eq (s₁ p) (s₂ p)]
    have h₁ := wInt_reRootedWeight_crossing₁_le G β J hβ hJ x₁ x₂ x₃ x₄ u p.1 p.2 hne
    have h₂ := wInt_reRootedWeight_crossing₂_le G β J hβ hJ x₁ x₂ x₃ x₄ u p.1 p.2 hne
    have h₁' : wInt w (D₁ p) ≤ E ^ 2 * wInt w (fun _ => 1) :=
      h₁.trans (mul_le_mul_of_nonneg_right hsq hZ0)
    have h₂' : wInt w (D₂ p) ≤ E ^ 2 * wInt w (fun _ => 1) :=
      h₂.trans (mul_le_mul_of_nonneg_right hsq hZ0)
    linarith
  calc wInt w (fun q => if ivWideShellEv b rlo rhi R n x₁ x₃ u j q ∧
        ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q then 1 else 0)
      ≤ wInt w (fun q => ∑ p ∈ S₁ ×ˢ S₂, (D₁ p q + D₂ p q)) := wInt_mono hw0 sL sSum hcover
    _ = ∑ p ∈ S₁ ×ˢ S₂, wInt w (fun q => D₁ p q + D₂ p q) :=
      wInt_finsetSum _ (fun p q => D₁ p q + D₂ p q) fun p _ => s₁₂ p
    _ ≤ ∑ _p ∈ S₁ ×ˢ S₂, 2 * E ^ 2 * wInt w (fun _ => 1) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring

/-- **The 4D infrared bound on sphere pairs (#25):** with `C` the constant of
`ising4d_critical_box_pointwise_ir`, for `‖a - u‖_∞ = r₁`, `‖c - u‖_∞ = r₂ - 1` and
`r₁ + 1 < r₂`: `⟨σ_a σ_c⟩_{B_n} ≤ C / (r₂ - 1 - r₁)²`. -/
theorem expectationJ_sphere_pair_le {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ (S : Finset (Site 4)) (x u : {v // v ∈ S}), u ≠ x →
      twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2)
    (n : ℕ) (u a c : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ} (hr : r₁ + 1 < r₂)
    (ha : supDist u.1 a.1 = r₁) (hc : supDist u.1 c.1 + 1 = r₂) :
    expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) {a, c} ≤
      C / ((r₂ - 1 - r₁ : ℕ) : ℝ) ^ 2 := by
  have htri := supDist_le_add u.1 a.1 c.1
  have hne : c ≠ a := fun h => by rw [h] at hc; omega
  have h := hIR (boxFinset 4 n) a c hne
  have hpair : pairSrc a c = {a, c} := pairSrc_of_ne hne.symm
  unfold twoPt at h
  rw [hpair] at h
  refine h.trans ?_
  change C / ((supDist a.1 c.1 : ℕ) : ℝ) ^ 2 ≤ _
  have hpos : (0 : ℝ) < ((r₂ - 1 - r₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r₂ - 1 - r₁)
  have hle : ((r₂ - 1 - r₁ : ℕ) : ℝ) ≤ ((supDist a.1 c.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : r₂ - 1 - r₁ ≤ supDist a.1 c.1)
  exact div_le_div_of_nonneg_left hC (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)

end Box

/-! ## D. Geometric blocks: the per-block factor and the sum over blocks -/

section Geo

/-- The numerical constant of the per-block factor. -/
def glueConst : ℝ := 442368

/-- **Per-block factor (P35-C8c, step 3).** For `r⁴ ≤ s` (the shell `[r, s)`):
`2 · 8(2r+1)³ · 8(2(s-1)+1)³ · (C / (s - 1 - r)²)² ≤ glueConst · C² / r` (`4 ≤ r`). -/
theorem glueFactor_le {C r s : ℝ} (hr : 4 ≤ r) (hs : r ^ 4 ≤ s) :
    2 * (8 * (2 * r + 1) ^ 3 * (8 * (2 * (s - 1) + 1) ^ 3)) * (C / (s - 1 - r) ^ 2) ^ 2 ≤
      glueConst * C ^ 2 / r := by
  have hr0 : 0 < r := by linarith
  have hr3 : (4 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hr4 : 16 * r ≤ r ^ 4 := by nlinarith
  have hs0 : 0 < s := by nlinarith
  have hd : s / 2 ≤ s - 1 - r := by nlinarith
  have hd0 : 0 < s - 1 - r := by linarith
  have h1 : (2 * r + 1) ^ 3 ≤ 27 * r ^ 3 := by
    have : 2 * r + 1 ≤ 3 * r := by linarith
    calc (2 * r + 1) ^ 3 ≤ (3 * r) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 27 * r ^ 3 := by ring
  have h2 : (2 * (s - 1) + 1) ^ 3 ≤ 8 * s ^ 3 := by
    have h0 : 0 ≤ 2 * (s - 1) + 1 := by nlinarith
    calc (2 * (s - 1) + 1) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
      _ = 8 * s ^ 3 := by ring
  have h3 : (s / 2) ^ 4 ≤ (s - 1 - r) ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have hA : 0 ≤ (2 * r + 1) ^ 3 := by positivity
  have hB : 0 ≤ (2 * (s - 1) + 1) ^ 3 := pow_nonneg (by nlinarith) 3
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, le_div_iff₀ hr0]
  have hd4 : 0 < (s - 1 - r) ^ 4 := by positivity
  rw [show 2 * (8 * (2 * r + 1) ^ 3 * (8 * (2 * (s - 1) + 1) ^ 3)) * (C ^ 2 / (s - 1 - r) ^ 4) * r =
    C ^ 2 * (128 * (2 * r + 1) ^ 3 * (2 * (s - 1) + 1) ^ 3 * r) / (s - 1 - r) ^ 4 by
      field_simp; ring, div_le_iff₀ hd4]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hprod : 128 * (2 * r + 1) ^ 3 * (2 * (s - 1) + 1) ^ 3 * r ≤ 27648 * s ^ 4 := by
    have hrs : r ^ 4 * s ^ 3 ≤ s ^ 4 := by
      calc r ^ 4 * s ^ 3 ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = s ^ 4 := by ring
    calc 128 * (2 * r + 1) ^ 3 * (2 * (s - 1) + 1) ^ 3 * r
        ≤ 128 * (27 * r ^ 3) * (8 * s ^ 3) * r := by gcongr
      _ = 27648 * (r ^ 4 * s ^ 3) := by ring
      _ ≤ 27648 * s ^ 4 := by linarith
  have : 27648 * s ^ 4 ≤ glueConst * (s - 1 - r) ^ 4 := by
    unfold glueConst
    have : (s / 2) ^ 4 = s ^ 4 / 16 := by ring
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (hprod.trans this) hC2]

/-- `r₁ = 4^{m^{2j}} ≥ 2^t · 2^j` for `t ≤ j`, `m ≥ 2`. -/
lemma two_pow_mul_le_ivGeoLo {m j t : ℕ} (hm : 2 ≤ m) (htj : t ≤ j) :
    2 ^ t * 2 ^ j ≤ ivGeoLo m j := by
  unfold ivGeoLo
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ m ^ (2 * j) :=
    calc 2 ^ j ≤ m ^ j := Nat.pow_le_pow_left hm j
      _ ≤ m ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 2 ^ t * 2 ^ j ≤ 2 ^ j * 2 ^ j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) htj)
    _ = 4 ^ j := by rw [← mul_pow]; norm_num
    _ ≤ 4 ^ m ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma four_le_ivGeoLo {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 4 ≤ ivGeoLo m j := by
  unfold ivGeoLo
  calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ m ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega))

/-- On block `j` with `m ≥ 4`: `r₁ + 1 < r₂` and `r₁⁴ ≤ r₂` (`r₂ = r₁^m`). -/
lemma ivGeo_shell_gap {m : ℕ} (hm : 4 ≤ m) (j : ℕ) :
    ivGeoLo m j + 1 < ivGeoHi m j ∧ ivGeoLo m j ^ 4 ≤ ivGeoHi m j := by
  have h4 : 4 ≤ ivGeoLo m j := four_le_ivGeoLo (by omega) j
  have hpow : ivGeoLo m j ^ 4 ≤ ivGeoHi m j := by
    rw [← ivGeoLo_pow]; exact Nat.pow_le_pow_right (by omega) hm
  refine ⟨?_, hpow⟩
  have : ivGeoLo m j * 4 ≤ ivGeoLo m j ^ 4 := by
    calc ivGeoLo m j * 4 ≤ ivGeoLo m j * ivGeoLo m j ^ 3 :=
          Nat.mul_le_mul_left _ (h4.trans (Nat.le_self_pow (by norm_num) _))
      _ = ivGeoLo m j ^ 4 := by ring
  omega

open Classical in
/-- **Per-block glue on geometric shells (P35-C8c, steps 2–3).** For `m ≥ 4`, any blocks `b`
and `t ≤ j`, with `C` the 4D infrared constant:
`Z_u[E^w_j ∧ no block hit] ≤ glueConst · C² · 2^{-t} 2^{-j} · Z_u[1]`. -/
theorem wInt_geoShell_notHit_le {m : ℕ} (hm : 4 ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ (S : Finset (Site 4)) (x u : {v // v ∈ S}), u ≠ x →
      twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2)
    (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n}) (b : ℕ → ℕ → Finset ℕ)
    (R j t : ℕ) (htj : t ≤ j) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => if ivWideShellEv b (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j)
            R n x₁ x₃ u j q ∧ ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q
          then 1 else 0) ≤
      glueConst * C ^ 2 * ((1 / 2) ^ t * (1 / 2) ^ j) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  obtain ⟨hgap, hpow⟩ := ivGeo_shell_gap hm j
  set r₁ := ivGeoLo m j with hr₁
  set r₂ := ivGeoHi m j with hr₂
  have hE := fun a c (ha : supDist u.1 a.1 = r₁) (hc : supDist u.1 c.1 + 1 = r₂) =>
    expectationJ_sphere_pair_le hC hIR n u a c hgap ha hc
  have hmain := wInt_wideShell_notHit_le n x₁ x₂ x₃ x₄ u b (fun _ j => ivGeoLo m j)
    (fun _ j => ivGeoHi m j) R j hgap _ hE
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_
    (wInt_nonneg (reRootedWeight_nonneg _ betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ u) fun _ => zero_le_one))
  -- the numerical factor
  have hS₁ := card_supDist_sphere_le n u.1 r₁
  have hS₂ : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = r₂).card ≤ 8 * (2 * (r₂ - 1) + 1) ^ 3 := by
    rw [Finset.filter_congr (q := fun c => supDist u.1 c.1 = r₂ - 1) fun c _ => by omega]
    exact card_supDist_sphere_le n u.1 (r₂ - 1)
  have hr₁1 : (4 : ℝ) ≤ r₁ := by exact_mod_cast four_le_ivGeoLo (by omega : 1 ≤ m) j
  have hpowR : (r₁ : ℝ) ^ 4 ≤ r₂ := by exact_mod_cast hpow
  have hcast : ((r₂ - 1 - r₁ : ℕ) : ℝ) = (r₂ : ℝ) - 1 - r₁ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcast₂ : (((r₂ - 1 : ℕ) : ℝ)) = (r₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfac := glueFactor_le (C := C) hr₁1 hpowR
  have hcard : (((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u.1 a.1 = r₁).card *
      ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = r₂).card : ℕ) : ℝ)) ≤
      8 * (2 * (r₁ : ℝ) + 1) ^ 3 * (8 * (2 * ((r₂ : ℝ) - 1) + 1) ^ 3) := by
    rw [← hcast₂]
    exact_mod_cast Nat.mul_le_mul hS₁ hS₂
  have hE0 : 0 ≤ (C / ((r₂ - 1 - r₁ : ℕ) : ℝ) ^ 2) ^ 2 := sq_nonneg _
  have hlo : (1 : ℝ) / r₁ ≤ (1 / 2) ^ t * (1 / 2) ^ j := by
    have h2 : (2 : ℝ) ^ t * 2 ^ j ≤ r₁ := by
      rw [hr₁]; exact_mod_cast two_pow_mul_le_ivGeoLo (by omega) htj
    calc (1 : ℝ) / r₁ ≤ 1 / ((2 : ℝ) ^ t * 2 ^ j) := one_div_le_one_div_of_le (by positivity) h2
      _ = (1 / 2) ^ t * (1 / 2) ^ j := by rw [one_div_pow, one_div_pow, one_div_mul_one_div]
  calc 2 * ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = r₁).card *
        ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun c => supDist u.1 c.1 + 1 = r₂).card : ℕ) : ℝ) *
        (C / ((r₂ - 1 - r₁ : ℕ) : ℝ) ^ 2) ^ 2
      ≤ 2 * (8 * (2 * (r₁ : ℝ) + 1) ^ 3 * (8 * (2 * ((r₂ : ℝ) - 1) + 1) ^ 3)) *
          (C / ((r₂ : ℝ) - 1 - r₁) ^ 2) ^ 2 := by
        rw [hcast] at hE0 ⊢
        exact mul_le_mul_of_nonneg_right (by linarith) hE0
    _ ≤ glueConst * C ^ 2 / r₁ := hfac
    _ = glueConst * C ^ 2 * (1 / r₁) := by ring
    _ ≤ glueConst * C ^ 2 * ((1 / 2) ^ t * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_left hlo (mul_nonneg (by norm_num [glueConst]) (sq_nonneg C))

/-- `Σ_{j ∈ T} 2^{-j} ≤ 2`. -/
lemma sum_half_pow_le (T : Finset ℕ) : ∑ j ∈ T, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hsub : T ⊆ Finset.range (T.sup id + 1) := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_geometric_two_le _)

open Classical in
/-- **Unconditional block glue on geometric shells (P35-C8c).** For `m ≥ 4`, any `L`, any blocks
`b` and any index sets `T` whose indices are all `≥ t R`, `InfVol4BlockGlue` holds for the wide
shell family on the shells `[4^{m^{2j}}, 4^{m^{2j+1}})` with `γ R = K · 2^{-t R}`, `K ≥ 0` an
absolute constant (`K = 2 · glueConst · C_IR²`). No hypothesis. -/
theorem infVol4BlockGlue_geo {m : ℕ} (hm : 4 ≤ m) (L : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (b : ℕ → ℕ → Finset ℕ) (t : ℕ → ℕ) (ht : ∀ R, ∀ j ∈ T R, t R ≤ j) :
    ∃ K : ℝ, 0 ≤ K ∧ InfVol4BlockGlue L T b
      (ivWideShellEv b (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j)
      (fun R => K * (1 / 2) ^ t R) := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  refine ⟨2 * glueConst * C ^ 2, by unfold glueConst; positivity, ?_⟩
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u => wInt_nonneg (reRootedWeight_nonneg G
    betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ ∅ _ ∅ X₁ X₃
  have hK0 : 0 ≤ glueConst * C ^ 2 := by unfold glueConst; positivity
  have hT : ∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) ≤
      2 * glueConst * C ^ 2 * (1 / 2) ^ t R := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := sum_half_pow_le (T R)
    have hp : (0 : ℝ) ≤ (1 / 2) ^ t R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hp)]
  calc ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R, wInt (ivRW n X₁ X₂ X₃ X₄ u)
        (fun q => if ivWideShellEv b (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j)
            R n X₁ X₃ u j q ∧ ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q
          then 1 else 0)
      ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R,
          glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) * Z u :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j hj =>
          wInt_geoShell_notHit_le hm hC.le hIR n X₁ X₂ X₃ X₄ u b R j (t R) (ht R j hj)
    _ = (∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j)) * ∑ u, Z u := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ ≤ (2 * glueConst * C ^ 2 * (1 / 2) ^ t R) * ivCard n X₁ X₂ X₃ X₄ :=
        mul_le_mul hT hsumZ (Finset.sum_nonneg fun u _ => hZ0 u)
          (by unfold glueConst; positivity)

/-- The glue error `K · 2^{-t R}` tends to `0` when `t → ∞`. -/
lemma tendsto_glue_error {K : ℝ} {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun R => K * (1 / 2 : ℝ) ^ t R) atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp ht
  simpa using h.const_mul K

/-! ### Headlines: the glue hypothesis dropped -/

/-- **`InfVol4BlockGlue` on #122's geometric blocks, unconditional (`m ≥ 4`).** -/
theorem infVol4BlockGlue_wideAnnuli {m : ℕ} (hm : 4 ≤ m) :
    ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
      InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
        (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
        (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
          (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  obtain ⟨K, hK, h⟩ := infVol4BlockGlue_geo hm (fun R => Nat.sqrt (Nat.sqrt R))
    (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
    (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
    (fun R => ivGeoJ m (Nat.sqrt (Nat.sqrt R)) / 2) fun R j hj => ivGeoIndex_ge hj
  exact ⟨_, fun R => mul_nonneg hK (by positivity),
    tendsto_glue_error (tendsto_ivGeoJ_half (by omega) hL), h⟩

/-- **`InfVol4BlockGlue` on #125's trimmed geometric blocks, unconditional (`m ≥ 4`).** -/
theorem infVol4BlockGlue_trimmedAnnuli {m : ℕ} (hm : 4 ≤ m) :
    ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
      InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
        (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
        (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
        (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
          (fun _ j => ivGeoLo m j) fun _ j => ivGeoHi m j) γ := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  obtain ⟨K, hK, h⟩ := infVol4BlockGlue_geo hm (fun R => Nat.sqrt (Nat.sqrt R))
    (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
    (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
    (fun R => ivGeoJ m (Nat.sqrt (Nat.sqrt R)) / 2)
    fun R j hj => ivGeoIndex_ge (ivGeoIndexTrim_subset _ _ hj)
  exact ⟨_, fun R => mul_nonneg hK (by positivity),
    tendsto_glue_error (tendsto_ivGeoJ_half (by omega) hL), h⟩

/-- **Headline (P35-C8c, #122 wide annuli, glue discharged):** for `m ≥ 4`, the wide moment
ratio (`η → 0`) and box mixing (`δ → 0`) alone give the 4D block-spin Wick limit and
`m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_of_wideAnnuli_uncondGlue
    {m : ℕ} (hm : 4 ≤ m) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η δ : ℕ → ℝ}
    (hη : ∀ R, 0 ≤ η R) (hδ : ∀ R, 0 ≤ δ R)
    (hηt : Tendsto η atTop (nhds 0)) (hδt : Tendsto δ atTop (nhds 0))
    (hmom : InfVol4WideMomentRatio (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) c₀ η)
    (hmix : InfVol4ReRootedBoxMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) δ) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨γ, hγ, hγt, hglue⟩ := infVol4BlockGlue_wideAnnuli hm
  exact adc_4d_infinite_volume_block_wick_of_wideAnnuli (by omega) hc₀ hc₁ hη hδ hγ hηt hδt hγt
    hmom hmix hglue

/-- **Headline (P35-C8c, #125 trimmed blocks, glue discharged):** for `m ≥ 4`, #125's
trimmed-block headline without `InfVol4BlockGlue`: the wide moment ratio on good points, the
bad-source weight, single-current box mixing and the buffer weight give the 4D block-spin Wick
limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue
    {m : ℕ} (hm : 4 ≤ m) {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut m j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨γ, hγ, hγt, hglue⟩ := infVol4BlockGlue_trimmedAnnuli hm
  exact adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_singleCurrent (by omega) hc₀ hc₁
    hη hη' hε hη'' hγ hηt hη't hεt hη''t hγt hon hbad hsingle hbuf hglue

/-- **The packet's form, `m = 4`:** #125's trimmed-block headline with `InfVol4BlockGlue`
dropped. -/
theorem adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue_four
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut 4 j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue le_rfl hc₀ hc₁ hη hη' hε hη''
    hηt hη't hεt hη''t hon hbad hsingle hbuf

end Geo

end Triviality
end Ising
end StatMech
