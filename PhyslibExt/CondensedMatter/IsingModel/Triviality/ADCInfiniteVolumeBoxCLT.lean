/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiplicityIntersection
public import PhyslibExt.CondensedMatter.IsingModel.FiniteVolumeRelabel
public import PhyslibExt.CondensedMatter.IsingModel.PlusStateDLRConsistency
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingState

/-!
# 4D block Wick deviation in the infinite-volume critical free state (P34-B)

This file takes the infinite-volume route to the `d = 4` block-spin fourth-cumulant bound. It
works directly in the critical infinite-volume free state `freeState 4 β_c(4) 0`, so the
free-boundary comparison `Box4FreeBCComparison` of `ADCRegularScaleExtraction` is not used.

## Proved without hypotheses

* **Bridge (A).** Integrals against the free box measure equal `graphS` Ising expectations
  (`integral_freeMeasure_eq_graphS`).
* **Infinite-volume correlations (B).** The two-point function of the infinite-volume state is
  `⟨σ_x σ_y⟩ = G(y - x)` with `G = freePhysTwoPoint 4 β_c(4)` (`ivTwo_eq`), and Lebowitz plus
  Aizenman's tree bound pass to the limit: `0 ≤ -U₄ ≤ 2 T` with
  `T(x) = Σ_{u ∈ ℤ⁴} Π G(u - xᵢ)` (`neg_ivUrsell4_bounds`).
* **Block moments (C).** `3 m₂² - m₄ = Σ_{x ∈ B⁴} -U₄(x)` for any finite block
  (`iv_block_cumulant`).
* **Sums (D, E, F).** Dyadic near/far power sums, an unconditional `G`-ball bound
  `Σ_{|w - c|_∞ ≤ L} G(w) ≤ K_b (2L+1)²` (`Gc_ball_le`), row power sums
  `Σ_u row(u)^p ≤ K_p (2R+1)^{4+2p}` for `p ≥ 3` (`ivRow_power_sum_le`), the split bound
  `Σ -U₄ ≤ (2/M) Σ' row⁴ + 12 n_b Σ' row³` (`iv_block_cumulant_le`), and
  `m₂(R) ≥ (2R+1)⁴ χ_R` (`ivBlockM2_ge`).

## Headline (two named inputs)

`adc_4d_infinite_volume_block_wick_tendsto_zero`: for the block `B_{2R} = [-2R, 2R]⁴`, under
`InfVol4ImprovedTreeDiagram L M` with `L_R / R → 0` and `M_R → ∞`, and
`InfVol4BallSusceptibilityLowerBound`,
`(3 m₂(R)² - m₄(R)) / m₂(R)² → 0` and `m₂(R) → ∞`.

* `InfVol4ImprovedTreeDiagram L M`: on `L_R`-separated quadruples, `-U₄ ≤ (2/M_R) T`. The case
  `M ≡ 1` is proved (`infVol4ImprovedTreeDiagram_one`); the content is `M_R → ∞`, the
  intersection-clustering improvement (the P35 line).
* `InfVol4BallSusceptibilityLowerBound`: `χ_R = Σ_{B_R} G ≥ c R²` for `R ≥ 1`. The matching
  upper bound is proved (`critical_ising_ball_susceptibility_le_dim_ge_three`).

## Scope notes

* The packet asked for the route to rest on one named Prop. That was not achievable here: the
  normalisation by `m₂²` needs a lower bound on `χ_R` of the same order as the proved upper bound,
  so a second input is required. Aizenman and Duminil-Copin handle this by restricting to
  regular scales; a regular-scale version of the headline is the natural next step.
* Only the normalised fourth-cumulant (Wick deviation) statement is proved. Convergence of the
  block-spin law (characteristic functions) needs an extra moment-to-distribution input, such as a
  Lee–Yang/Newman bound for block spins, which is not in the repository and is not attempted.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021). Theorem and section numbers were not re-checked
  against the paper for this file.
* M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. Free boxes as Ising models on `graphS`, and the infinite-volume free state -/

section Bridge

variable {d : ℕ}

/-- Relabelling of the box `Λ_n` from the `sctBox` vertex type to the `boxFinset` subtype. -/
def ivBoxEquiv (d n : ℕ) : sctBox d n ≃ {x // x ∈ boxFinset d n} where
  toFun x := ⟨x.1, mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Relabelling invariance of finite-volume expectations, for an arbitrary observable. -/
lemma isingExpectation_relabel_obs {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (σ : V ≃ W) (hσ : ∀ x y, G.Adj x y ↔ H.Adj (σ x) (σ y)) (β h : ℝ)
    (F : ConfigSpace V → ℝ) :
    isingExpectation G β h F =
      isingExpectation H β h (fun ω => F (isingCfgEquiv σ ω)) := by
  unfold isingExpectation
  rw [← Equiv.sum_comp (isingCfgEquiv σ) (fun ω => isingProb G β h ω * F ω)]
  apply Finset.sum_congr rfl
  intro ω _
  rw [isingProb_isingCfgEquiv G H σ hσ]

/-- **Free box measure as an Ising expectation on `graphS`:** for every observable `F`,
`∫ F d(freeMeasure d n β 0)` is the `graphS d (boxFinset d n)` expectation of `F` evaluated on the
configuration glued to the (irrelevant) minus field outside `Λ_n`. -/
theorem integral_freeMeasure_eq_graphS (n : ℕ) (β : ℝ) (F : ConfigSpace (Site d) → ℝ) :
    ∫ ω, F ω ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) =
      isingExpectation (graphS d (boxFinset d n)) β 0
        (fun ω => F (glue (minusField d) (isingCfgEquiv (ivBoxEquiv d n) ω))) := by
  change (∫ ω, F ω ∂(fvMeasure (minusField d) n (bondFinsetInternal d n) β 0)) = _
  rw [integral_fvMeasure_eq_sum,
    ← isingExpectation_relabel_obs (sctBoxGraph d n) (graphS d (boxFinset d n)) (ivBoxEquiv d n)
      (fun _ _ => Iff.rfl) β 0 (fun τ => F (glue (minusField d) τ))]
  unfold isingExpectation
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [sct_fvProb_eq_isingProb]

/-- Spins of the glued configuration inside the box. -/
lemma spin_glue_ivBox {n : ℕ} (ω : ConfigSpace {x // x ∈ boxFinset d n}) {x : Site d}
    (hx : x ∈ boxFinset d n) :
    spin (glue (minusField d) (isingCfgEquiv (ivBoxEquiv d n) ω)) x = spin ω ⟨x, hx⟩ := by
  have hx' : x ∈ box d n := mem_boxFinset.mp hx
  have hg : glue (minusField d) (isingCfgEquiv (ivBoxEquiv d n) ω) x =
      isingCfgEquiv (ivBoxEquiv d n) ω ⟨x, hx'⟩ := glue_mem _ _ hx'
  unfold spin
  rw [hg]
  rfl

/-- Product-of-spins observables are continuous on the configuration space. -/
lemma continuous_spin_mul_spin (x y : Site d) :
    Continuous (fun ω : ConfigSpace (Site d) => spin ω x * spin ω y) :=
  (continuous_spin_apply x).mul (continuous_spin_apply y)

lemma continuous_spin_mul4 (x₁ x₂ x₃ x₄ : Site d) :
    Continuous (fun ω : ConfigSpace (Site d) =>
      spin ω x₁ * spin ω x₂ * spin ω x₃ * spin ω x₄) :=
  (((continuous_spin_apply x₁).mul (continuous_spin_apply x₂)).mul
    (continuous_spin_apply x₃)).mul (continuous_spin_apply x₄)

end Bridge

/-! ## B. Infinite-volume correlations of the critical free state -/

section InfiniteVolume

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The infinite-volume free state of the critical `d = 4` Ising model, as a measure. -/
noncomputable abbrev ivState : Measure (ConfigSpace (Site 4)) :=
  (freeState 4 (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4)))

/-- Infinite-volume two-point function `⟨σ_x σ_y⟩_{β_c(4)}`. -/
noncomputable def ivTwo (x y : Site 4) : ℝ := ∫ ω, spin ω x * spin ω y ∂ivState

/-- Infinite-volume four-point function `⟨σ_{x₁} σ_{x₂} σ_{x₃} σ_{x₄}⟩_{β_c(4)}`. -/
noncomputable def ivFour (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ∫ ω, spin ω x₁ * spin ω x₂ * spin ω x₃ * spin ω x₄ ∂ivState

/-- Infinite-volume four-point Ursell function at `β_c(4)`. -/
noncomputable def ivUrsell4 (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ivFour x₁ x₂ x₃ x₄ - ivTwo x₁ x₂ * ivTwo x₃ x₄ - ivTwo x₁ x₃ * ivTwo x₂ x₄ -
    ivTwo x₁ x₄ * ivTwo x₂ x₃

/-- Infinite-volume tree diagram `T(x₁,x₂,x₃,x₄) = ∑_{u ∈ ℤ⁴} ∏ᵢ G(u - xᵢ)` at `β_c(4)`. -/
noncomputable def ivTree (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ∑' u : Site 4, Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄)

lemma betaC_four_nonneg_iv : 0 ≤ Ising.betaC 4 := betaC_four_pos.le

lemma Gc_nonneg (z : Site 4) : 0 ≤ Gc z := by
  let n : ℕ := Finset.univ.sup fun i : Fin 4 => (z i).natAbs
  have hzn : z ∈ boxFinset 4 n := by
    rw [mem_boxFinset]
    intro i
    exact Finset.le_sup (f := fun j : Fin 4 => (z j).natAbs) (Finset.mem_univ i)
  have hle := freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le (boxFinset 4 n)
    ⟨Percolation.origin 4, origin_mem_boxFinset 4 n⟩ ⟨z, hzn⟩
  have hzsub : z - Percolation.origin 4 = z := by
    ext i; simp [Percolation.origin]
  rw [hzsub] at hle
  exact (freeCorr_nonneg 4 betaC_four_pos.le (boxFinset 4 n) _ _).trans hle

/-- Every site lies in all large boxes. -/
lemma eventually_mem_boxFinset (x : Site 4) : ∀ᶠ n : ℕ in atTop, x ∈ boxFinset 4 n := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i : Fin 4 => (x i).natAbs)] with n hn
  rw [mem_boxFinset]
  intro i
  exact (Finset.le_sup (f := fun j : Fin 4 => (x j).natAbs) (Finset.mem_univ i)).trans hn

/-- Box two-point integral as a `graphS` two-point function. -/
lemma integral_freeMeasure_spinProd_pairSrc {n : ℕ} {x y : Site 4} (hx : x ∈ boxFinset 4 n)
    (hy : y ∈ boxFinset 4 n) :
    ∫ ω, spinProd (pairSrc x y) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))) =
      twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [integral_freeMeasure_eq_graphS, isingExpectation_eq_expectationObsJ_unitEdge]
  unfold twoPt expectationJ expectationObsJ
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [spinProd_pairSrc, spin_glue_ivBox ω hx, spin_glue_ivBox ω hy]

/-- Box four-point integral as a `graphS` four-point function. -/
lemma integral_freeMeasure_spinProd_quadSrc {n : ℕ} {x₁ x₂ x₃ x₄ : Site 4}
    (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n)
    (h₄ : x₄ ∈ boxFinset 4 n) :
    ∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))) =
      fourPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ := by
  rw [integral_freeMeasure_eq_graphS, isingExpectation_eq_expectationObsJ_unitEdge]
  unfold fourPt expectationJ expectationObsJ
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [spinProd_quadSrc, spin_glue_ivBox ω h₁, spin_glue_ivBox ω h₂, spin_glue_ivBox ω h₃,
    spin_glue_ivBox ω h₄]

lemma ivTwo_eq_integral_spinProd (x y : Site 4) :
    ivTwo x y = ∫ ω, spinProd (pairSrc x y) ω ∂ivState := by
  unfold ivTwo
  congr 1
  funext ω
  rw [spinProd_pairSrc]

lemma ivFour_eq_integral_spinProd (x₁ x₂ x₃ x₄ : Site 4) :
    ivFour x₁ x₂ x₃ x₄ = ∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω ∂ivState := by
  unfold ivFour
  congr 1
  funext ω
  rw [spinProd_quadSrc]

/-- Box two-point functions converge to `ivTwo`. -/
lemma tendsto_box_twoPt (x y : Site 4) :
    Tendsto (fun n => ∫ ω, spinProd (pairSrc x y) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))))
      atTop (nhds (ivTwo x y)) := by
  rw [ivTwo_eq_integral_spinProd]
  exact integral_freeMeasure_spinProd_tendsto_freeState 4 _ betaC_four_pos.le _

lemma tendsto_box_fourPt (x₁ x₂ x₃ x₄ : Site 4) :
    Tendsto (fun n => ∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))))
      atTop (nhds (ivFour x₁ x₂ x₃ x₄)) := by
  rw [ivFour_eq_integral_spinProd]
  exact integral_freeMeasure_spinProd_tendsto_freeState 4 _ betaC_four_pos.le _

/-- `ivTwo x y ≤ G(y - x)`. -/
lemma ivTwo_le (x y : Site 4) : ivTwo x y ≤ Gc (y - x) := by
  refine le_of_tendsto (tendsto_box_twoPt x y) ?_
  filter_upwards [eventually_mem_boxFinset x, eventually_mem_boxFinset y] with n hx hy
  rw [integral_freeMeasure_spinProd_pairSrc hx hy, twoPt_graphS_unitEdge_eq_freeCorr]
  exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ _ _

/-- `G(y - x) ≤ ivTwo x y`, by translating boxes. -/
lemma le_ivTwo (x y : Site 4) : Gc (y - x) ≤ ivTwo x y := by
  set z := y - x with hz
  -- `Gc z` is the limit of `⟨σ₀ σ_z⟩_{Λ_m}`
  have hG : Tendsto (fun m => ∫ ω, spinProd (pairSrc (Percolation.origin 4) z) ω
      ∂(freeMeasure 4 m (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))))
      atTop (nhds (Gc z)) := by
    have h := tendsto_box_twoPt (Percolation.origin 4) z
    have hval : ivTwo (Percolation.origin 4) z = Gc z := by
      by_cases h0 : z = Percolation.origin 4
      · rw [h0]
        unfold ivTwo freePhysTwoPoint
        rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
        have : (fun ω : ConfigSpace (Site 4) =>
            spin ω (Percolation.origin 4) * spin ω (Percolation.origin 4)) = fun _ => 1 := by
          funext ω; unfold spin; split_ifs <;> norm_num
        rw [this]
        simp
      · unfold freePhysTwoPoint freeTwoPoint
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ivTwo_eq_integral_spinProd,
          pairSrc_of_ne (Ne.symm h0)]
    rwa [hval] at h
  have h2 : Tendsto (fun m => ∫ ω, spinProd (pairSrc x y) ω
      ∂(freeMeasure 4 (2 * m) (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4))))
      atTop (nhds (ivTwo x y)) :=
    (tendsto_box_twoPt x y).comp
      (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  refine le_of_tendsto_of_tendsto hG h2 ?_
  -- compare `Λ_m` with `x + Λ_m ⊆ Λ_{2m}`
  filter_upwards [eventually_mem_boxFinset z, eventually_mem_boxFinset x] with m hzm hxm
  have h0m : Percolation.origin 4 ∈ boxFinset 4 m := origin_mem_boxFinset 4 m
  have hx2 : x ∈ boxFinset 4 (2 * m) := boxFinset_mono (by omega) hxm
  have hy2 : y ∈ boxFinset 4 (2 * m) := by
    have := add_mem_boxFinset_two_mul hzm hxm
    rwa [hz, sub_add_cancel] at this
  rw [integral_freeMeasure_spinProd_pairSrc h0m hzm, integral_freeMeasure_spinProd_pairSrc hx2 hy2,
    twoPt_graphS_unitEdge_eq_freeCorr, twoPt_graphS_unitEdge_eq_freeCorr]
  have hsub : (boxFinset 4 m).image (fun w => w + x) ⊆ boxFinset 4 (2 * m) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact add_mem_boxFinset_two_mul hv hxm
  have htr := freeCorr_translate (Ising.betaC 4) (boxFinset 4 m) x
    ⟨Percolation.origin 4, h0m⟩ ⟨z, hzm⟩
  have hmono := freeCorr_mono_subset betaC_four_pos.le hsub
    ⟨Percolation.origin 4 + x, Finset.mem_image_of_mem _ h0m⟩
    ⟨z + x, Finset.mem_image_of_mem _ hzm⟩
  have e1 : (⟨Percolation.origin 4 + x, hsub (Finset.mem_image_of_mem _ h0m)⟩ :
      {v // v ∈ boxFinset 4 (2 * m)}) = ⟨x, hx2⟩ :=
    Subtype.ext (by ext i; simp [Percolation.origin])
  have e2 : (⟨z + x, hsub (Finset.mem_image_of_mem _ hzm)⟩ :
      {v // v ∈ boxFinset 4 (2 * m)}) = ⟨y, hy2⟩ :=
    Subtype.ext (by simp [hz])
  rw [e1, e2] at hmono
  exact htr.symm.le.trans hmono

/-- `ivTwo x y = G(y - x)`: the infinite-volume free state is translation invariant at the
level of two-point functions. -/
lemma ivTwo_eq (x y : Site 4) : ivTwo x y = Gc (y - x) :=
  le_antisymm (ivTwo_le x y) (le_ivTwo x y)

lemma Gc_origin : Gc (Percolation.origin 4) = 1 := by
  unfold freePhysTwoPoint; simp

lemma sub_self_eq_origin (x : Site 4) : x - x = Percolation.origin 4 := by
  ext i; simp [Percolation.origin]

/-- Pointwise infrared bound in `supDist` form. -/
lemma Gc_le_supDist {C : ℝ}
    (hC : ∀ y : Site 4, y ≠ Percolation.origin 4 →
      Gc y ≤ C / ((Finset.univ.sup fun i => (y i).natAbs : ℕ) : ℝ) ^ 2)
    {x u : Site 4} (h : 1 ≤ supDist x u) : Gc (u - x) ≤ C / (supDist x u : ℝ) ^ 2 := by
  have hne : u - x ≠ Percolation.origin 4 := by
    intro h0
    have : u = x := by
      funext i
      have := congrFun h0 i
      simp only [Pi.sub_apply, Percolation.origin] at this
      omega
    rw [this, supDist_eq_zero_iff.mpr rfl] at h
    omega
  have := hC (u - x) hne
  simpa [supDist] using this

/-- Uniform quartic sums of `G(· - x)` over finite sets. -/
lemma Gc_quartic_sum_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y : Site 4, y ≠ Percolation.origin 4 →
      Gc y ≤ C / ((Finset.univ.sup fun i => (y i).natAbs : ℕ) : ℝ) ^ 2)
    (x : Site 4) (S : Finset (Site 4)) :
    ∑ u ∈ S, Gc (u - x) ^ 4 ≤ 1 + 16 / 15 * (625 * C ^ 4) := by
  have h := quartic_sum_le_of_dyadic S (g := fun u => Gc (u - x)) (ρ := supDist x)
    (C := C) (K := 625) hC0 (by norm_num) (fun u => Gc_nonneg _)
    (fun u _ hu => by
      rw [supDist_eq_zero_iff.mp hu, sub_self_eq_origin, Gc_origin])
    (fun u hu => Gc_le_supDist hC hu)
    (fun j => card_dyadicAnnulus_supDist_le S x j)
  refine h.trans (add_le_add ?_ le_rfl)
  have hsub : S.filter (fun u => supDist x u = 0) ⊆ {x} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_singleton]
    exact supDist_eq_zero_iff.mp hu.2
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  exact_mod_cast this

lemma Gc_quartic_summable (x : Site 4) : Summable (fun u : Site 4 => Gc (u - x) ^ 4) := by
  obtain ⟨C, hC, hpt⟩ := ising4d_critical_pointwise_le
  exact summable_of_sum_le (fun u => by have := Gc_nonneg (u - x); positivity)
    (fun S => Gc_quartic_sum_le hC.le hpt x S)

lemma prod4_le_sum_pow4 {a b c e : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a * b * c * e ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 := by
  have h1 : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : c * e ≤ (c ^ 2 + e ^ 2) / 2 := by nlinarith [sq_nonneg (c - e)]
  have h3 : (a ^ 2 + b ^ 2) / 2 * ((c ^ 2 + e ^ 2) / 2) ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - c ^ 2 - e ^ 2), sq_nonneg (a ^ 2 - b ^ 2),
      sq_nonneg (c ^ 2 - e ^ 2), sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  calc a * b * c * e = (a * b) * (c * e) := by ring
    _ ≤ (a ^ 2 + b ^ 2) / 2 * ((c ^ 2 + e ^ 2) / 2) :=
        mul_le_mul h1 h2 (mul_nonneg hc he) (by positivity)
    _ ≤ _ := h3

lemma prod4_le_prod4 {a b c e a' b' c' e' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : e ≤ e') :
    a * b * c * e ≤ a' * b' * c' * e' :=
  mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc
    (mul_nonneg (ha.trans h1) (hb.trans h2))) h4 he
    (mul_nonneg (mul_nonneg (ha.trans h1) (hb.trans h2)) (hc.trans h3))

/-- The tree-diagram summand is summable (pointwise infrared bound). -/
lemma ivTree_summable (x₁ x₂ x₃ x₄ : Site 4) :
    Summable (fun u : Site 4 => Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄)) := by
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => prod4_le_sum_pow4 (Gc_nonneg _)
    (Gc_nonneg _) (Gc_nonneg _) (Gc_nonneg _))
    ((((Gc_quartic_summable x₁).add (Gc_quartic_summable x₂)).add
      (Gc_quartic_summable x₃)).add (Gc_quartic_summable x₄))
  have := Gc_nonneg (u - x₁); have := Gc_nonneg (u - x₂); have := Gc_nonneg (u - x₃)
  have := Gc_nonneg (u - x₄); positivity

lemma ivTree_nonneg (x₁ x₂ x₃ x₄ : Site 4) : 0 ≤ ivTree x₁ x₂ x₃ x₄ :=
  tsum_nonneg fun u => by
    have := Gc_nonneg (u - x₁); have := Gc_nonneg (u - x₂); have := Gc_nonneg (u - x₃)
    have := Gc_nonneg (u - x₄); positivity

/-- **Aizenman's tree-diagram bound and Lebowitz's inequality in infinite volume:**
`0 ≤ -U₄(x) ≤ 2 T(x)` at `β_c(4)`, by passing to the limit from the free boxes. -/
theorem neg_ivUrsell4_bounds (x₁ x₂ x₃ x₄ : Site 4) :
    0 ≤ -ivUrsell4 x₁ x₂ x₃ x₄ ∧ -ivUrsell4 x₁ x₂ x₃ x₄ ≤ 2 * ivTree x₁ x₂ x₃ x₄ := by
  set ν : ℕ → Measure (ConfigSpace (Site 4)) := fun n =>
    (freeMeasure 4 n (Ising.betaC 4) 0 : Measure (ConfigSpace (Site 4)))
  set t2 : Site 4 → Site 4 → ℕ → ℝ := fun a b n => ∫ ω, spinProd (pairSrc a b) ω ∂ν n
  set b : ℕ → ℝ := fun n => -(∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω ∂ν n -
    t2 x₁ x₂ n * t2 x₃ x₄ n - t2 x₁ x₃ n * t2 x₂ x₄ n - t2 x₁ x₄ n * t2 x₂ x₃ n)
  have hb : Tendsto b atTop (nhds (-ivUrsell4 x₁ x₂ x₃ x₄)) := by
    unfold ivUrsell4
    exact (((((tendsto_box_fourPt x₁ x₂ x₃ x₄).sub ((tendsto_box_twoPt x₁ x₂).mul
      (tendsto_box_twoPt x₃ x₄))).sub ((tendsto_box_twoPt x₁ x₃).mul
      (tendsto_box_twoPt x₂ x₄))).sub ((tendsto_box_twoPt x₁ x₄).mul
      (tendsto_box_twoPt x₂ x₃)))).neg
  have hev : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 2 * ivTree x₁ x₂ x₃ x₄ := by
    filter_upwards [eventually_mem_boxFinset x₁, eventually_mem_boxFinset x₂,
      eventually_mem_boxFinset x₃, eventually_mem_boxFinset x₄] with n h₁ h₂ h₃ h₄
    set G := graphS 4 (boxFinset 4 n)
    set J := unitEdgeCoupling G
    have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
    have hbn : b n = -ursell4 G (Ising.betaC 4) J ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ := by
      simp only [b, t2, ν]
      rw [integral_freeMeasure_spinProd_quadSrc h₁ h₂ h₃ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₂, integral_freeMeasure_spinProd_pairSrc h₃ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₃, integral_freeMeasure_spinProd_pairSrc h₂ h₄,
        integral_freeMeasure_spinProd_pairSrc h₁ h₄, integral_freeMeasure_spinProd_pairSrc h₂ h₃]
      rfl
    have hA := aizenman_tree_graph_bound G betaC_four_pos.le hJ
      ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩
    rw [hbn]
    refine ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
    have htp : ∀ (a : Site 4) (ha : a ∈ boxFinset 4 n) (u : {v // v ∈ boxFinset 4 n}),
        0 ≤ twoPt G (Ising.betaC 4) J ⟨a, ha⟩ u ∧
          twoPt G (Ising.betaC 4) J ⟨a, ha⟩ u ≤ Gc (u.1 - a) := by
      intro a ha u
      refine ⟨twoPt_nonneg_of_ferro G betaC_four_pos.le hJ _ _, ?_⟩
      simp only [G, J]
      rw [twoPt_graphS_unitEdge_eq_freeCorr]
      exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ _ _
    calc ∑ u : {v // v ∈ boxFinset 4 n}, twoPt G (Ising.betaC 4) J ⟨x₁, h₁⟩ u *
          twoPt G (Ising.betaC 4) J ⟨x₂, h₂⟩ u * twoPt G (Ising.betaC 4) J ⟨x₃, h₃⟩ u *
          twoPt G (Ising.betaC 4) J ⟨x₄, h₄⟩ u
        ≤ ∑ u : {v // v ∈ boxFinset 4 n},
            Gc (u.1 - x₁) * Gc (u.1 - x₂) * Gc (u.1 - x₃) * Gc (u.1 - x₄) :=
          Finset.sum_le_sum fun u _ => prod4_le_prod4 (htp x₁ h₁ u).1 (htp x₂ h₂ u).1
            (htp x₃ h₃ u).1 (htp x₄ h₄ u).1 (htp x₁ h₁ u).2 (htp x₂ h₂ u).2 (htp x₃ h₃ u).2
            (htp x₄ h₄ u).2
      _ = ∑ u ∈ boxFinset 4 n, Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄) :=
          Finset.sum_coe_sort (boxFinset 4 n)
            (fun u => Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄))
      _ ≤ ivTree x₁ x₂ x₃ x₄ :=
          (ivTree_summable x₁ x₂ x₃ x₄).sum_le_tsum _ fun u _ => by
            have := Gc_nonneg (u - x₁); have := Gc_nonneg (u - x₂)
            have := Gc_nonneg (u - x₃); have := Gc_nonneg (u - x₄); positivity
  exact ⟨ge_of_tendsto hb (hev.mono fun _ h => h.1), le_of_tendsto hb (hev.mono fun _ h => h.2)⟩

end InfiniteVolume

/-! ## C. Block moments in infinite volume -/

section BlockMoments

variable {V : Type*} [Fintype V] (e : V → Site 4)

lemma ivState_integrable {F : ConfigSpace (Site 4) → ℝ} (hF : Continuous F) :
    Integrable F ivState := by
  have := (BoundedContinuousFunction.mkOfCompact
    (⟨F, hF⟩ : C(ConfigSpace (Site 4), ℝ))).integrable ivState
  exact this

/-- Block second moment in infinite volume. -/
theorem iv_block_m2 :
    ∫ ω, (∑ v : V, spin ω (e v)) ^ 2 ∂ivState = ∑ a : V, ∑ b : V, ivTwo (e a) (e b) := by
  have hexp : (fun ω : ConfigSpace (Site 4) => (∑ v : V, spin ω (e v)) ^ 2) =
      fun ω => ∑ a : V, ∑ b : V, spin ω (e a) * spin ω (e b) := by
    funext ω; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum _ (fun a _ => ivState_integrable
    (continuous_finsetSum _ fun b _ => continuous_spin_mul_spin (e a) (e b)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => ivState_integrable (continuous_spin_mul_spin (e a) (e b)))]
  rfl

/-- Block fourth moment in infinite volume. -/
theorem iv_block_m4 :
    ∫ ω, (∑ v : V, spin ω (e v)) ^ 4 ∂ivState =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ivFour (e a) (e b) (e c) (e d) := by
  have hexp : (fun ω : ConfigSpace (Site 4) => (∑ v : V, spin ω (e v)) ^ 4) =
      fun ω => ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
        spin ω (e a) * spin ω (e b) * spin ω (e c) * spin ω (e d) := by
    funext ω
    rw [show (∑ v : V, spin ω (e v)) ^ 4 = (∑ v : V, spin ω (e v)) ^ 2 *
      (∑ v : V, spin ω (e v)) ^ 2 by ring, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hexp]
  have hc : ∀ a b c d : V, Continuous (fun ω : ConfigSpace (Site 4) =>
      spin ω (e a) * spin ω (e b) * spin ω (e c) * spin ω (e d)) :=
    fun a b c d => continuous_spin_mul4 _ _ _ _
  rw [integral_finsetSum _ (fun a _ => ivState_integrable (continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => hc a b c d))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => ivState_integrable (continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun d _ => hc a b c d))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun c _ => ivState_integrable (continuous_finsetSum _ fun d _ =>
    hc a b c d))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => ivState_integrable (hc a b c d))]
  rfl

/-- **Infinite-volume block Wick deviation as a sum of Ursell functions:**
`3 ⟨T²⟩² - ⟨T⁴⟩ = ∑_{a,b,c,d} (-U₄)`. -/
theorem iv_block_cumulant :
    3 * (∫ ω, (∑ v : V, spin ω (e v)) ^ 2 ∂ivState) ^ 2 -
        ∫ ω, (∑ v : V, spin ω (e v)) ^ 4 ∂ivState =
      ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, -ivUrsell4 (e a) (e b) (e c) (e d) := by
  rw [iv_block_m2, iv_block_m4]
  set t : V → V → ℝ := fun a b => ivTwo (e a) (e b)
  set m := ∑ a : V, ∑ b : V, t a b
  have e1 : ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a b * t c d = m ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  have e2 : ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a c * t b d = m ^ 2 := by
    rw [← e1]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have e3 : ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a d * t b c = m ^ 2 := by
    rw [← e1]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b : V, ∑ c : V, ∑ d : V, t a d * t b c
        = ∑ b : V, ∑ d : V, ∑ c : V, t a d * t b c :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ d : V, ∑ b : V, ∑ c : V, t a d * t b c := Finset.sum_comm
  calc 3 * m ^ 2 - ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ivFour (e a) (e b) (e c) (e d)
      = (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a b * t c d) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a c * t b d) +
          (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, t a d * t b c) -
          ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ivFour (e a) (e b) (e c) (e d) := by
        rw [e1, e2, e3]; ring
    _ = ∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V,
          (t a b * t c d + t a c * t b d + t a d * t b c - ivFour (e a) (e b) (e c) (e d)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [t, ivUrsell4]; ring

end BlockMoments

/-! ## D. Near and far sums over the tree-diagram vertex -/

section Sums

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **Dyadic power sums** (`p ≥ 3`): if `1 ≤ ρ` on `S`, `g ≤ C / ρ²` on `S` and the dyadic
shells `{2^j ≤ ρ < 2^(j+1)}` have at most `K · 16^j` points, then `∑_S g^p ≤ (4/3) K C^p`. -/
theorem power_sum_le_of_dyadic {α : Type*} (S : Finset α) {g : α → ℝ} {ρ : α → ℕ} {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hg0 : ∀ u, 0 ≤ g u) (hρ : ∀ u ∈ S, 1 ≤ ρ u)
    (hgC : ∀ u ∈ S, g u ≤ C / (ρ u : ℝ) ^ 2)
    (hcount : ∀ j, ((dyadicAnnulus S ρ j).card : ℝ) ≤ K * 16 ^ j) {p : ℕ} (hp : 3 ≤ p) :
    ∑ u ∈ S, g u ^ p ≤ 4 / 3 * (K * C ^ p) := by
  classical
  set N := (S.image fun u => Nat.log 2 (ρ u)).sup id + 1
  have hfib : ∑ u ∈ S, g u ^ p =
      ∑ j ∈ Finset.range N, ∑ u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ p := by
    refine (Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _).symm
    rw [Finset.mem_range]
    have : Nat.log 2 (ρ u) ≤ (S.image fun u => Nat.log 2 (ρ u)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hu)
    omega
  have hshell : ∀ j, ∑ u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ p ≤
      K * C ^ p * (1 / 4 : ℝ) ^ j := by
    intro j
    have hpt : ∀ u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ p ≤ C ^ p / (64 : ℝ) ^ j := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hρ1 := hρ u hu.1
      have hj : 2 ^ j ≤ ρ u := by rw [← hu.2]; exact Nat.pow_log_le_self 2 (by omega)
      have hj' : (2 : ℝ) ^ j ≤ (ρ u : ℝ) := by exact_mod_cast hj
      have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hgu : g u ≤ C / (4 : ℝ) ^ j := by
        refine (hgC u hu.1).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
        rw [← h4]
        exact pow_le_pow_left₀ (by positivity) hj' 2
      have h64 : (64 : ℝ) ^ j ≤ ((4 : ℝ) ^ j) ^ p := by
        rw [← pow_mul, show (64 : ℝ) = 4 ^ 3 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      calc g u ^ p ≤ (C / (4 : ℝ) ^ j) ^ p := pow_le_pow_left₀ (hg0 u) hgu p
        _ = C ^ p / ((4 : ℝ) ^ j) ^ p := by rw [div_pow]
        _ ≤ C ^ p / (64 : ℝ) ^ j :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h64
    have hsub : S.filter (fun u => Nat.log 2 (ρ u) = j) ⊆ dyadicAnnulus S ρ j := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hρ1 := hρ u hu.1
      rw [mem_dyadicAnnulus]
      refine ⟨hu.1, ?_, ?_⟩
      · rw [← hu.2]; exact Nat.pow_log_le_self 2 (by omega)
      · rw [← hu.2]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hcard : ((S.filter (fun u => Nat.log 2 (ρ u) = j)).card : ℝ) ≤ K * 16 ^ j :=
      (by exact_mod_cast Finset.card_le_card hsub : _ ≤ ((dyadicAnnulus S ρ j).card : ℝ)).trans
        (hcount j)
    calc ∑ u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ p
        ≤ ∑ _u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), C ^ p / (64 : ℝ) ^ j :=
          Finset.sum_le_sum hpt
      _ = ((S.filter (fun u => Nat.log 2 (ρ u) = j)).card : ℝ) * (C ^ p / (64 : ℝ) ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K * 16 ^ j) * (C ^ p / (64 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K * C ^ p * (1 / 4 : ℝ) ^ j := by
          rw [show (64 : ℝ) ^ j = 16 ^ j * 4 ^ j by rw [← mul_pow]; norm_num, one_div_pow]
          field_simp
  rw [hfib]
  calc ∑ j ∈ Finset.range N, ∑ u ∈ S.filter (fun u => Nat.log 2 (ρ u) = j), g u ^ p
      ≤ ∑ j ∈ Finset.range N, K * C ^ p * (1 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hshell j
    _ = K * C ^ p * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ K * C ^ p * (4 / 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j ≤ ∑' j, (1 / 4 : ℝ) ^ j :=
              Summable.sum_le_tsum _ (fun j _ => by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          _ = 4 / 3 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              norm_num
    _ = 4 / 3 * (K * C ^ p) := by ring

/-- Sup norm `‖u‖_∞` on `ℤ⁴`. -/
def supNorm4 (u : Site 4) : ℕ := supDist (Percolation.origin 4) u

lemma natAbs_le_supNorm4 (u : Site 4) (i : Fin 4) : (u i).natAbs ≤ supNorm4 u := by
  have := Finset.le_sup (f := fun i => (u i - Percolation.origin 4 i).natAbs) (Finset.mem_univ i)
  simpa [supNorm4, supDist, Percolation.origin] using this

lemma exists_natAbs_eq_supNorm4 (u : Site 4) : ∃ i, (u i).natAbs = supNorm4 u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => (u i - Percolation.origin 4 i).natAbs)
  exact ⟨i, by simpa [supNorm4, supDist, Percolation.origin] using hi.symm⟩

/-- **Far power sums:** if `f ≤ A / ‖u‖²` wherever `‖u‖ ≥ T`, then
`∑_{u ∈ S, ‖u‖ ≥ T} f^p ≤ (4/3) · 625 T⁴ (A / T²)^p` for `p ≥ 3`. -/
theorem far_power_sum_le (S : Finset (Site 4)) {T : ℕ} (hT : 1 ≤ T) {A : ℝ} (hA : 0 ≤ A)
    {f : Site 4 → ℝ} (hf0 : ∀ u, 0 ≤ f u)
    (hf : ∀ u ∈ S, T ≤ supNorm4 u → f u ≤ A / (supNorm4 u : ℝ) ^ 2) {p : ℕ} (hp : 3 ≤ p) :
    ∑ u ∈ S.filter (fun u => T ≤ supNorm4 u), f u ^ p ≤
      4 / 3 * (625 * (T : ℝ) ^ 4 * (A / (T : ℝ) ^ 2) ^ p) := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine power_sum_le_of_dyadic _ (ρ := fun u => supNorm4 u / T) (by positivity) (by positivity)
    hf0 (fun u hu => ?_) (fun u hu => ?_) (fun j => ?_) hp
  · rw [Finset.mem_filter] at hu
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hu.2)
  · rw [Finset.mem_filter] at hu
    have hρ1 : 1 ≤ supNorm4 u / T := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hu.2)
    have hρpos : (0 : ℝ) < ((supNorm4 u / T : ℕ) : ℝ) := by exact_mod_cast hρ1
    have hle : ((supNorm4 u / T : ℕ) : ℝ) * T ≤ (supNorm4 u : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (supNorm4 u) T
    refine (hf u hu.1 hu.2).trans ?_
    rw [div_div, ← mul_pow]
    refine div_le_div_of_nonneg_left hA (by positivity) ?_
    rw [mul_comm]
    exact pow_le_pow_left₀ (by positivity) hle 2
  · have hsub : dyadicAnnulus (S.filter fun u => T ≤ supNorm4 u) (fun u => supNorm4 u / T) j ⊆
        (S.filter fun u => T ≤ supNorm4 u).filter
          (fun u => supDist (Percolation.origin 4) u ≤ T * 2 ^ (j + 1)) := by
      intro u hu
      rw [mem_dyadicAnnulus] at hu
      rw [Finset.mem_filter]
      refine ⟨hu.1, ?_⟩
      have h2 := hu.2.2
      have : supNorm4 u < 2 ^ (j + 1) * T := (Nat.div_lt_iff_lt_mul (by omega)).mp h2
      change supNorm4 u ≤ T * 2 ^ (j + 1)
      rw [mul_comm]; omega
    have hc := (Finset.card_le_card hsub).trans
      (card_filter_supDist_le_le _ (Percolation.origin 4) (T * 2 ^ (j + 1)))
    have hc' : ((dyadicAnnulus (S.filter fun u => T ≤ supNorm4 u)
        (fun u => supNorm4 u / T) j).card : ℝ) ≤ ((2 * (T * 2 ^ (j + 1)) + 1) ^ 4 : ℕ) := by
      exact_mod_cast hc
    refine hc'.trans ?_
    push_cast
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : (2 : ℝ) * (T * 2 ^ (j + 1)) + 1 ≤ 5 * T * 2 ^ j := by
      have : (1 : ℝ) ≤ T * 2 ^ j := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ (by norm_num))
      rw [pow_succ]; nlinarith
    calc ((2 : ℝ) * (T * 2 ^ (j + 1)) + 1) ^ 4 ≤ (5 * T * 2 ^ j) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ = 625 * (T : ℝ) ^ 4 * 16 ^ j := by
          rw [show (16 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring

/-- **Near power sums:** `∑_{u ∈ S, ‖u‖ < T} f^p ≤ (2T+1)⁴ a^p` when `0 ≤ f ≤ a` there. -/
theorem near_power_sum_le (S : Finset (Site 4)) (T : ℕ) {a : ℝ} {f : Site 4 → ℝ}
    (ha0 : 0 ≤ a) (hf0 : ∀ u, 0 ≤ f u) (hf : ∀ u ∈ S, supNorm4 u < T → f u ≤ a) (p : ℕ) :
    ∑ u ∈ S.filter (fun u => supNorm4 u < T), f u ^ p ≤ (2 * T + 1 : ℝ) ^ 4 * a ^ p := by
  classical
  have hcard : ((S.filter (fun u => supNorm4 u < T)).card : ℝ) ≤ (2 * T + 1 : ℝ) ^ 4 := by
    have hsub : S.filter (fun u => supNorm4 u < T) ⊆
        S.filter (fun u => supDist (Percolation.origin 4) u ≤ T) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.le⟩
    have := (Finset.card_le_card hsub).trans (card_filter_supDist_le_le S (Percolation.origin 4) T)
    exact_mod_cast this
  calc ∑ u ∈ S.filter (fun u => supNorm4 u < T), f u ^ p
      ≤ ∑ _u ∈ S.filter (fun u => supNorm4 u < T), a ^ p := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_filter] at hu
        exact pow_le_pow_left₀ (hf0 u) (hf u hu.1 hu.2) p
    _ = ((S.filter (fun u => supNorm4 u < T)).card : ℝ) * a ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * T + 1 : ℝ) ^ 4 * a ^ p := by
        have ha : 0 ≤ a ^ p := pow_nonneg ha0 p
        exact mul_le_mul_of_nonneg_right hcard ha

end Sums

/-! ## E. Row bounds for the tree-diagram vertex sum -/

section Rows

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The row sum `Σ_{x ∈ B_{2R}} G(u - x)` of the tree-diagram vertex `u`. -/
noncomputable def ivRow (R : ℕ) (u : Site 4) : ℝ := ∑ x ∈ boxFinset 4 (2 * R), Gc (u - x)

lemma ivRow_nonneg (R : ℕ) (u : Site 4) : 0 ≤ ivRow R u :=
  Finset.sum_nonneg fun _ _ => Gc_nonneg _

lemma supDist_sub_sub (u a b : Site 4) : supDist (u - a) (u - b) = supDist a b := by
  unfold supDist
  congr 1
  funext i
  rw [show (u - b) i - (u - a) i = -(b i - a i) by simp only [Pi.sub_apply]; ring,
    Int.natAbs_neg]

/-- Ball bound for `G` (unconditional): a set of sites within sup-distance `L` of a centre carries
`G`-mass at most `K_b (2L+1)²`. -/
theorem Gc_ball_le :
    ∃ Kb : ℝ, 0 < Kb ∧ ∀ (L : ℕ) (S : Finset (Site 4)) (c : Site 4),
      (∀ w ∈ S, supDist c w ≤ L) → ∑ w ∈ S, Gc w ≤ Kb * (2 * L + 1 : ℝ) ^ 2 := by
  classical
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  obtain ⟨C, hC, hpt⟩ := ising4d_critical_pointwise_le
  have hβ := betaC_four_pos
  refine ⟨C0 / Ising.betaC 4 + 4 * C, by positivity, fun L S c hS => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w => supNorm4 w ≤ L)]
  have hA : ∑ w ∈ S.filter (fun w => supNorm4 w ≤ L), Gc w ≤
      C0 / Ising.betaC 4 * (2 * L + 1 : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := boxFinset 4 L) ?_
      fun z _ _ => Gc_nonneg z).trans (hball L)
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [mem_boxFinset]
    intro i
    exact (natAbs_le_supNorm4 w i).trans hw.2
  have hfar : ∀ w ∈ S.filter (fun w => ¬ supNorm4 w ≤ L), Gc w ≤ C / ((L : ℝ) + 1) ^ 2 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hL1 : L + 1 ≤ supNorm4 w := by omega
    have hne : w ≠ Percolation.origin 4 := by
      intro h0
      have : supNorm4 w = 0 := by
        rw [h0]; exact supDist_eq_zero_iff.mpr rfl
      omega
    have h1 := hpt w hne
    have hs : ((Finset.univ.sup fun i => (w i).natAbs : ℕ) : ℝ) = (supNorm4 w : ℝ) := by
      simp [supNorm4, supDist, Percolation.origin]
    rw [hs] at h1
    have hcast : (L : ℝ) + 1 ≤ (supNorm4 w : ℝ) := by exact_mod_cast hL1
    refine h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) hcast 2
  have hcard : ((S.filter (fun w => ¬ supNorm4 w ≤ L)).card : ℝ) ≤ (2 * L + 1 : ℝ) ^ 4 := by
    have hsub : S.filter (fun w => ¬ supNorm4 w ≤ L) ⊆ S.filter (fun w => supDist c w ≤ L) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hS w hw.1⟩
    have := (Finset.card_le_card hsub).trans (card_filter_supDist_le_le S c L)
    exact_mod_cast this
  have hB : ∑ w ∈ S.filter (fun w => ¬ supNorm4 w ≤ L), Gc w ≤ 4 * C * (2 * L + 1 : ℝ) ^ 2 := by
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hsq : (2 * L + 1 : ℝ) ^ 2 ≤ 4 * ((L : ℝ) + 1) ^ 2 := by nlinarith
    calc ∑ w ∈ S.filter (fun w => ¬ supNorm4 w ≤ L), Gc w
        ≤ ((S.filter (fun w => ¬ supNorm4 w ≤ L)).card : ℝ) * (C / ((L : ℝ) + 1) ^ 2) := by
          have := Finset.sum_le_card_nsmul _ _ _ hfar
          simpa [nsmul_eq_mul] using this
      _ ≤ (2 * L + 1 : ℝ) ^ 4 * (C / ((L : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * (2 * L + 1 : ℝ) ^ 2 * ((2 * L + 1 : ℝ) ^ 2 / ((L : ℝ) + 1) ^ 2) := by
          field_simp
      _ ≤ C * (2 * L + 1 : ℝ) ^ 2 * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          exact hsq
      _ = 4 * C * (2 * L + 1 : ℝ) ^ 2 := by ring
  calc _ ≤ C0 / Ising.betaC 4 * (2 * L + 1 : ℝ) ^ 2 + 4 * C * (2 * L + 1 : ℝ) ^ 2 :=
        add_le_add hA hB
    _ = (C0 / Ising.betaC 4 + 4 * C) * (2 * L + 1 : ℝ) ^ 2 := by ring

/-- Near rows: if `‖u‖_∞ < 4R` then `row(u) ≤ C0/β_c (12R+1)²`. -/
lemma ivRow_near {C0 : ℝ}
    (hball : ∀ R : ℕ, ∑ z ∈ boxFinset 4 R, Gc z ≤ C0 / Ising.betaC 4 * ((2 * R + 1 : ℝ) ^ 2))
    (R : ℕ) (u : Site 4) (hu : supNorm4 u < 4 * R) :
    ivRow R u ≤ C0 / Ising.betaC 4 * ((2 * (6 * R : ℕ) + 1 : ℝ) ^ 2) := by
  classical
  unfold ivRow
  have hsub : (boxFinset 4 (2 * R)).image (fun x => u - x) ⊆ boxFinset 4 (6 * R) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [mem_boxFinset] at hx ⊢
    intro i
    have h1 := natAbs_le_supNorm4 u i
    have h2 := hx i
    have h3 : ((u - x) i).natAbs ≤ (u i).natAbs + (x i).natAbs := by
      simp only [Pi.sub_apply]; exact Int.natAbs_sub_le _ _
    omega
  calc ∑ x ∈ boxFinset 4 (2 * R), Gc (u - x)
      = ∑ z ∈ (boxFinset 4 (2 * R)).image (fun x => u - x), Gc z := by
        rw [Finset.sum_image]
        intro x₁ _ x₂ _ h
        exact sub_right_inj.mp h
    _ ≤ ∑ z ∈ boxFinset 4 (6 * R), Gc z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => Gc_nonneg z
    _ ≤ _ := hball (6 * R)

/-- Far rows: if `‖u‖_∞ ≥ 4R ≥ 4` then `row(u) ≤ 4C(4R+1)⁴ / ‖u‖²`. -/
lemma ivRow_far {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ y : Site 4, y ≠ Percolation.origin 4 →
      Gc y ≤ C / ((Finset.univ.sup fun i => (y i).natAbs : ℕ) : ℝ) ^ 2)
    {R : ℕ} (hR : 1 ≤ R) (u : Site 4) (hu : 4 * R ≤ supNorm4 u) :
    ivRow R u ≤ ((4 * R + 1 : ℝ) ^ 4 * (4 * C)) / (supNorm4 u : ℝ) ^ 2 := by
  classical
  unfold ivRow
  obtain ⟨i0, hi0⟩ := exists_natAbs_eq_supNorm4 u
  have hs0 : (0 : ℝ) < (supNorm4 u : ℝ) := by
    have : 1 ≤ supNorm4 u := by omega
    exact_mod_cast this
  have hpt' : ∀ x ∈ boxFinset 4 (2 * R), Gc (u - x) ≤ 4 * C / (supNorm4 u : ℝ) ^ 2 := by
    intro x hx
    rw [mem_boxFinset] at hx
    have hxi := hx i0
    have hsub : supNorm4 u ≤ ((u - x) i0).natAbs + (x i0).natAbs := by
      rw [← hi0]
      have : u i0 = (u - x) i0 + x i0 := by simp
      rw [this]
      exact Int.natAbs_add_le _ _
    have hle := natAbs_le_supNorm4 (u - x) i0
    have h2 : supNorm4 u ≤ 2 * supNorm4 (u - x) := by omega
    have hne : u - x ≠ Percolation.origin 4 := by
      intro h0
      have : supNorm4 (u - x) = 0 := by rw [h0]; exact supDist_eq_zero_iff.mpr rfl
      omega
    have h1 := hpt (u - x) hne
    have hs : ((Finset.univ.sup fun i => ((u - x) i).natAbs : ℕ) : ℝ) =
        (supNorm4 (u - x) : ℝ) := by
      simp [supNorm4, supDist, Percolation.origin]
    rw [hs] at h1
    have hpos : (0 : ℝ) < (supNorm4 (u - x) : ℝ) := by
      have : 1 ≤ supNorm4 (u - x) := by omega
      exact_mod_cast this
    have h2' : (supNorm4 u : ℝ) ≤ 2 * (supNorm4 (u - x) : ℝ) := by exact_mod_cast h2
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (supNorm4 u : ℝ) ^ 2 ≤ 4 * (supNorm4 (u - x) : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc ∑ x ∈ boxFinset 4 (2 * R), Gc (u - x)
      ≤ ((boxFinset 4 (2 * R)).card : ℝ) * (4 * C / (supNorm4 u : ℝ) ^ 2) := by
        have := Finset.sum_le_card_nsmul _ _ _ hpt'
        simpa [nsmul_eq_mul] using this
    _ = _ := by
        rw [boxFinset_card]
        push_cast
        ring

end Rows

/-! ## F. Named inputs and the headline -/

section Headline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **Row power sums (unconditional):** for `p ≥ 3`, `R ≥ 1` and every finite set of tree
vertices, `Σ_u row(u)^p ≤ K_p (2R+1)^{4+2p}` with `K_p = 256 α^p + (40000/3) β^p`. -/
theorem ivRow_power_sum_le :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ p : ℕ, 3 ≤ p → ∀ R : ℕ, 1 ≤ R → ∀ S : Finset (Site 4),
      ∑ u ∈ S, ivRow R u ^ p ≤
        (256 * α ^ p + 40000 / 3 * β ^ p) *
          ((2 * R + 1 : ℝ) ^ 4 * ((2 * R + 1 : ℝ) ^ 2) ^ p) := by
  classical
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  obtain ⟨C, hC, hpt⟩ := ising4d_critical_pointwise_le
  have hβc := betaC_four_pos
  have hα0 : 0 ≤ C0 / Ising.betaC 4 := div_nonneg hC0pos.le hβc.le
  refine ⟨36 * (C0 / Ising.betaC 4), 36 * C, by positivity, by positivity,
    fun p hp R hR S => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set r : ℝ := 2 * R + 1 with hr
  have hr0 : 0 < r := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => supNorm4 u < 4 * R)]
  have hfilt : S.filter (fun u => ¬ supNorm4 u < 4 * R) =
      S.filter (fun u => 4 * R ≤ supNorm4 u) :=
    Finset.filter_congr fun u _ => not_lt
  rw [hfilt]
  have hnear := near_power_sum_le S (4 * R)
    (a := C0 / Ising.betaC 4 * ((2 * ((6 * R : ℕ) : ℝ) + 1) ^ 2))
    (mul_nonneg hα0 (sq_nonneg _)) (ivRow_nonneg R) (fun u _ hu => ivRow_near hball R u hu) p
  have hfar := far_power_sum_le S (T := 4 * R) (by omega)
    (A := (4 * R + 1 : ℝ) ^ 4 * (4 * C)) (by positivity) (ivRow_nonneg R)
    (fun u _ hu => ivRow_far hC.le hpt hR u hu) hp
  have hn1 : (2 * ((4 * R : ℕ) : ℝ) + 1) ^ 4 ≤ 256 * r ^ 4 := by
    push_cast
    have h : (2 * (4 * (R : ℝ)) + 1) ≤ 4 * r := by rw [hr]; linarith
    calc (2 * (4 * (R : ℝ)) + 1) ^ 4 ≤ (4 * r) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
      _ = 256 * r ^ 4 := by ring
  have hn2 : C0 / Ising.betaC 4 * ((2 * ((6 * R : ℕ) : ℝ) + 1) ^ 2) ≤
      36 * (C0 / Ising.betaC 4) * r ^ 2 := by
    push_cast
    have h : (2 * (6 * (R : ℝ)) + 1) ≤ 6 * r := by rw [hr]; linarith
    have h6 : (2 * (6 * (R : ℝ)) + 1) ^ 2 ≤ 36 * r ^ 2 := by
      calc (2 * (6 * (R : ℝ)) + 1) ^ 2 ≤ (6 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        _ = 36 * r ^ 2 := by ring
    calc C0 / Ising.betaC 4 * (2 * (6 * (R : ℝ)) + 1) ^ 2
        ≤ C0 / Ising.betaC 4 * (36 * r ^ 2) := mul_le_mul_of_nonneg_left h6 hα0
      _ = _ := by ring
  have hf1 : ((4 * R : ℕ) : ℝ) ^ 4 ≤ 16 * r ^ 4 := by
    push_cast
    have h : 4 * (R : ℝ) ≤ 2 * r := by rw [hr]; linarith
    calc (4 * (R : ℝ)) ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
      _ = 16 * r ^ 4 := by ring
  have hf2 : (4 * R + 1 : ℝ) ^ 4 * (4 * C) / ((4 * R : ℕ) : ℝ) ^ 2 ≤ 36 * C * r ^ 2 := by
    have hpos : (0 : ℝ) < ((4 * R : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((4 * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * R)
      positivity
    rw [div_le_iff₀ hpos]
    push_cast
    have h1 : (4 * (R : ℝ) + 1) ≤ 2 * r := by rw [hr]; linarith
    have h2 : r ^ 2 ≤ 9 * (R : ℝ) ^ 2 := by rw [hr]; nlinarith
    calc (4 * (R : ℝ) + 1) ^ 4 * (4 * C) ≤ (2 * r) ^ 4 * (4 * C) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 4) (by positivity)
      _ = 64 * C * r ^ 2 * r ^ 2 := by ring
      _ ≤ 64 * C * r ^ 2 * (9 * (R : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 36 * C * r ^ 2 * (4 * (R : ℝ)) ^ 2 := by ring
  have e1 : ∑ u ∈ S.filter (fun u => supNorm4 u < 4 * R), ivRow R u ^ p ≤
      256 * (36 * (C0 / Ising.betaC 4)) ^ p * (r ^ 4 * (r ^ 2) ^ p) := by
    refine hnear.trans ?_
    calc (2 * ((4 * R : ℕ) : ℝ) + 1) ^ 4 *
          (C0 / Ising.betaC 4 * ((2 * ((6 * R : ℕ) : ℝ) + 1) ^ 2)) ^ p
        ≤ (256 * r ^ 4) * (36 * (C0 / Ising.betaC 4) * r ^ 2) ^ p :=
          mul_le_mul hn1 (pow_le_pow_left₀ (mul_nonneg hα0 (sq_nonneg _)) hn2 p)
            (pow_nonneg (mul_nonneg hα0 (sq_nonneg _)) p) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have e2 : ∑ u ∈ S.filter (fun u => 4 * R ≤ supNorm4 u), ivRow R u ^ p ≤
      40000 / 3 * (36 * C) ^ p * (r ^ 4 * (r ^ 2) ^ p) := by
    refine hfar.trans ?_
    have hA0 : 0 ≤ (4 * R + 1 : ℝ) ^ 4 * (4 * C) / ((4 * R : ℕ) : ℝ) ^ 2 := by positivity
    calc 4 / 3 * (625 * ((4 * R : ℕ) : ℝ) ^ 4 *
          ((4 * R + 1 : ℝ) ^ 4 * (4 * C) / ((4 * R : ℕ) : ℝ) ^ 2) ^ p)
        ≤ 4 / 3 * (625 * (16 * r ^ 4) * (36 * C * r ^ 2) ^ p) := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  calc _ ≤ 256 * (36 * (C0 / Ising.betaC 4)) ^ p * (r ^ 4 * (r ^ 2) ^ p) +
        40000 / 3 * (36 * C) ^ p * (r ^ 4 * (r ^ 2) ^ p) := add_le_add e1 e2
    _ = _ := by ring

/-- The `G`-ball bound transported to rows: from any `a` in the block, the sites `b` with
`‖a - b‖_∞ < L` carry `Σ_b G(u - b) ≤ K_b (2L+1)²`. -/
lemma ivRow_ball {Kb : ℝ}
    (hballG : ∀ (L : ℕ) (S : Finset (Site 4)) (c : Site 4),
      (∀ w ∈ S, supDist c w ≤ L) → ∑ w ∈ S, Gc w ≤ Kb * (2 * L + 1 : ℝ) ^ 2)
    (R L : ℕ) (u : Site 4) (a : {v // v ∈ boxFinset 4 (2 * R)}) :
    ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
      (fun b => supDist a.1 b.1 < L), Gc (u - b.1) ≤ Kb * (2 * L + 1 : ℝ) ^ 2 := by
  classical
  set F := (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
    (fun b => supDist a.1 b.1 < L)
  calc ∑ b ∈ F, Gc (u - b.1) = ∑ w ∈ F.image (fun b => u - b.1), Gc w :=
        (Finset.sum_image fun b₁ _ b₂ _ h => Subtype.ext (sub_right_inj.mp h)).symm
    _ ≤ Kb * (2 * L + 1 : ℝ) ^ 2 := by
        refine hballG L _ (u - a.1) fun w hw => ?_
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        rw [supDist_sub_sub]
        exact (Finset.mem_filter.mp hb).2.le

/-- Interchange of a four-fold finite sum with a summable series. -/
lemma sum4_tsum_comm {V : Type*} [Fintype V] (F : V → V → V → V → Site 4 → ℝ)
    (hF : ∀ a b c d, Summable (F a b c d)) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑' u, F a b c d u = ∑' u, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d u := by
  have h1 : ∀ a b c, Summable (fun u => ∑ d, F a b c d u) := fun a b c =>
    summable_sum fun d _ => hF a b c d
  have h2 : ∀ a b, Summable (fun u => ∑ c, ∑ d, F a b c d u) := fun a b =>
    summable_sum fun c _ => h1 a b c
  have h3 : ∀ a, Summable (fun u => ∑ b, ∑ c, ∑ d, F a b c d u) := fun a =>
    summable_sum fun b _ => h2 a b
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑' u, F a b c d u
      = ∑ a, ∑ b, ∑ c, ∑' u, ∑ d, F a b c d u :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ =>
            (Summable.tsum_finsetSum (f := fun d u => F a b c d u) fun d _ => hF a b c d).symm
    _ = ∑ a, ∑ b, ∑' u, ∑ c, ∑ d, F a b c d u :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          (Summable.tsum_finsetSum (f := fun c u => ∑ d, F a b c d u)
            fun c _ => h1 a b c).symm
    _ = ∑ a, ∑' u, ∑ b, ∑ c, ∑ d, F a b c d u :=
        Finset.sum_congr rfl fun a _ =>
          (Summable.tsum_finsetSum (f := fun b u => ∑ c, ∑ d, F a b c d u)
            fun b _ => h2 a b).symm
    _ = _ := (Summable.tsum_finsetSum (f := fun a u => ∑ b, ∑ c, ∑ d, F a b c d u)
            fun a _ => h3 a).symm

/-- Weight of a quadruple in the split bound: `2/m` if it is `L`-separated, `2` otherwise. -/
noncomputable def ivSepWeight (R L : ℕ) (m : ℝ) (a b c d : {v // v ∈ boxFinset 4 (2 * R)}) : ℝ :=
  if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L a b c d then
    2 / m else 2

/-- The summand `Π G(u - xᵢ)` of the infinite-volume tree diagram. -/
noncomputable def ivTreeTerm (x₁ x₂ x₃ x₄ u : Site 4) : ℝ :=
  Gc (u - x₁) * Gc (u - x₂) * Gc (u - x₃) * Gc (u - x₄)

lemma ivTreeTerm_nonneg (x₁ x₂ x₃ x₄ u : Site 4) : 0 ≤ ivTreeTerm x₁ x₂ x₃ x₄ u := by
  have := Gc_nonneg (u - x₁); have := Gc_nonneg (u - x₂); have := Gc_nonneg (u - x₃)
  have := Gc_nonneg (u - x₄); unfold ivTreeTerm; positivity

/-- Pointwise in the vertex `u`: the weighted quadruple sum is at most
`(2/m) row(u)⁴ + 12 n_b row(u)³`. -/
lemma ivSepWeight_sum_le (R L : ℕ) {m nb : ℝ} (hm : 0 < m)
    (hrow : ∀ (u : Site 4) (a : {v // v ∈ boxFinset 4 (2 * R)}),
      ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
        (fun b => supDist a.1 b.1 < L), Gc (u - b.1) ≤ nb) (u : Site 4) :
    ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
        ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u ≤
      (2 / m) * ivRow R u ^ 4 + 12 * nb * ivRow R u ^ 3 := by
  classical
  have hm2 : 0 ≤ 2 / m := by positivity
  have hg0 : ∀ v : {v // v ∈ boxFinset 4 (2 * R)}, 0 ≤ Gc (u - v.1) := fun v => Gc_nonneg _
  have hrowg : ∑ v : {v // v ∈ boxFinset 4 (2 * R)}, Gc (u - v.1) = ivRow R u :=
    Finset.sum_coe_sort (boxFinset 4 (2 * R)) (fun x => Gc (u - x))
  have hle : ∀ a b c d : {v // v ∈ boxFinset 4 (2 * R)},
      ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u ≤
        (2 / m) * ivTreeTerm a.1 b.1 c.1 d.1 u +
          2 * (if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L
              a b c d then 0 else ivTreeTerm a.1 b.1 c.1 d.1 u) := by
    intro a b c d
    have h0 := ivTreeTerm_nonneg a.1 b.1 c.1 d.1 u
    unfold ivSepWeight
    split_ifs
    · linarith
    · nlinarith
  have hall : ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
        ivTreeTerm a.1 b.1 c.1 d.1 u = ivRow R u ^ 4 := by
    rw [← hrowg]
    unfold ivTreeTerm
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hnear : (∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
        if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L
          a b c d then 0 else ivTreeTerm a.1 b.1 c.1 d.1 u) ≤ 6 * nb * ivRow R u ^ 3 := by
    rw [← hrowg]
    exact near_quadruple_sum_le_of_ball (fun a b : {v // v ∈ boxFinset 4 (2 * R)} =>
      supDist a.1 b.1) L hg0 (fun a => hrow u a)
  calc _ ≤ ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
          ((2 / m) * ivTreeTerm a.1 b.1 c.1 d.1 u +
            2 * (if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L
              a b c d then 0 else ivTreeTerm a.1 b.1 c.1 d.1 u)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hle a b c d
    _ = (2 / m) * (∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
            ivTreeTerm a.1 b.1 c.1 d.1 u) +
        2 * (∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
          ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
            if Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L
              a b c d then 0 else ivTreeTerm a.1 b.1 c.1 d.1 u) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 / m) * ivRow R u ^ 4 + 2 * (6 * nb * ivRow R u ^ 3) := by
        rw [hall]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear (by norm_num))
    _ = _ := by ring

/-- **Split cumulant bound:** if separated quadruples satisfy `-U₄ ≤ (2/m) T` and rows satisfy
the ball bound `nb`, then `Σ_{x ∈ B⁴} -U₄(x) ≤ (2/m) Σ'_u row⁴ + 12 nb Σ'_u row³`. -/
theorem iv_block_cumulant_le (R L : ℕ) {m nb : ℝ} (hm : 0 < m)
    (hsep : ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
      Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) L x₁ x₂ x₃ x₄ →
        -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1 ≤ (2 / m) * ivTree x₁.1 x₂.1 x₃.1 x₄.1)
    (hrow : ∀ (u : Site 4) (a : {v // v ∈ boxFinset 4 (2 * R)}),
      ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
        (fun b => supDist a.1 b.1 < L), Gc (u - b.1) ≤ nb)
    (h4 : Summable fun u => ivRow R u ^ 4) (h3 : Summable fun u => ivRow R u ^ 3) :
    ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
        -ivUrsell4 a.1 b.1 c.1 d.1 ≤
      (2 / m) * ∑' u, ivRow R u ^ 4 + 12 * nb * ∑' u, ivRow R u ^ 3 := by
  have hsumm : ∀ a b c d : {v // v ∈ boxFinset 4 (2 * R)},
      Summable (fun u => ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u) :=
    fun a b c d => (ivTree_summable a.1 b.1 c.1 d.1).mul_left _
  have step1 : ∀ a b c d : {v // v ∈ boxFinset 4 (2 * R)},
      -ivUrsell4 a.1 b.1 c.1 d.1 ≤
        ∑' u, ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u := by
    intro a b c d
    rw [Summable.tsum_mul_left _ (f := fun u => ivTreeTerm a.1 b.1 c.1 d.1 u)
      (ivTree_summable a.1 b.1 c.1 d.1)]
    change -ivUrsell4 a.1 b.1 c.1 d.1 ≤ ivSepWeight R L m a b c d * ivTree a.1 b.1 c.1 d.1
    unfold ivSepWeight
    split_ifs with hs
    · exact hsep a b c d hs
    · exact (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).2
  have hsQ : Summable (fun u => ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ b : {v // v ∈ boxFinset 4 (2 * R)}, ∑ c : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
          ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u) :=
    summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c _ =>
      summable_sum fun d _ => hsumm a b c d
  calc _ ≤ ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
          ∑' u, ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => step1 a b c d
    _ = ∑' u, ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
          ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u :=
        sum4_tsum_comm (fun a b c d u => ivSepWeight R L m a b c d * ivTreeTerm a.1 b.1 c.1 d.1 u)
          hsumm
    _ ≤ ∑' u, ((2 / m) * ivRow R u ^ 4 + 12 * nb * ivRow R u ^ 3) :=
        Summable.tsum_le_tsum (ivSepWeight_sum_le R L hm hrow) hsQ
          ((h4.mul_left _).add (h3.mul_left _))
    _ = _ := by
        rw [Summable.tsum_add (h4.mul_left _) (h3.mul_left _),
          Summable.tsum_mul_left _ h4, Summable.tsum_mul_left _ h3]

/-- The block `B_{2R} = [-2R, 2R]⁴` second and fourth moments of the critical infinite-volume
free state. -/
noncomputable def ivBlockM2 (R : ℕ) : ℝ :=
  ∫ ω, (∑ x ∈ boxFinset 4 (2 * R), spin ω x) ^ 2 ∂ivState

/-- See `ivBlockM2`. -/
noncomputable def ivBlockM4 (R : ℕ) : ℝ :=
  ∫ ω, (∑ x ∈ boxFinset 4 (2 * R), spin ω x) ^ 4 ∂ivState

lemma ivBlock_sum_eq (R : ℕ) (ω : ConfigSpace (Site 4)) :
    ∑ x ∈ boxFinset 4 (2 * R), spin ω x =
      ∑ v : {v // v ∈ boxFinset 4 (2 * R)}, spin ω v.1 :=
  (Finset.sum_coe_sort _ (fun x => spin ω x)).symm

lemma ivBlockM2_eq (R : ℕ) :
    ivBlockM2 R = ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ivTwo a.1 b.1 := by
  unfold ivBlockM2
  simp_rw [ivBlock_sum_eq R]
  exact iv_block_m2 (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4)

lemma ivBlock_cumulant_eq (R : ℕ) :
    3 * ivBlockM2 R ^ 2 - ivBlockM4 R =
      ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
          -ivUrsell4 a.1 b.1 c.1 d.1 := by
  unfold ivBlockM2 ivBlockM4
  simp_rw [ivBlock_sum_eq R]
  exact iv_block_cumulant (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4)

/-- **Block second moment lower bound (unconditional):** `m₂(R) ≥ (2R+1)⁴ χ_R`, where
`χ_R = Σ_{z ∈ B_R} G(z)`. -/
lemma ivBlockM2_ge (R : ℕ) :
    (2 * R + 1 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, Gc z ≤ ivBlockM2 R := by
  classical
  rw [ivBlockM2_eq]
  simp_rw [ivTwo_eq]
  set B := boxFinset 4 (2 * R)
  have hconv : ∑ a : {v // v ∈ B}, ∑ b : {v // v ∈ B}, Gc (b.1 - a.1) =
      ∑ a ∈ B, ∑ b ∈ B, Gc (b - a) :=
    calc ∑ a : {v // v ∈ B}, ∑ b : {v // v ∈ B}, Gc (b.1 - a.1)
        = ∑ a : {v // v ∈ B}, ∑ b ∈ B, Gc (b - a.1) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort B (fun b => Gc (b - a.1))
      _ = ∑ a ∈ B, ∑ b ∈ B, Gc (b - a) := Finset.sum_coe_sort B (fun a => ∑ b ∈ B, Gc (b - a))
  rw [hconv]
  have hsub : boxFinset 4 R ⊆ B := by
    intro a ha
    rw [mem_boxFinset] at ha ⊢
    intro i; have := ha i; omega
  have hinner : ∀ a ∈ boxFinset 4 R, ∑ z ∈ boxFinset 4 R, Gc z ≤ ∑ b ∈ B, Gc (b - a) := by
    intro a ha
    have himg : (boxFinset 4 R).image (fun w => a + w) ⊆ B := by
      intro b hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
      rw [mem_boxFinset] at ha hw ⊢
      intro i
      have h1 := ha i; have h2 := hw i
      have h3 : ((a + w) i).natAbs ≤ (a i).natAbs + (w i).natAbs := by
        simp only [Pi.add_apply]; exact Int.natAbs_add_le _ _
      omega
    calc ∑ z ∈ boxFinset 4 R, Gc z
        = ∑ b ∈ (boxFinset 4 R).image (fun w => a + w), Gc (b - a) := by
          rw [Finset.sum_image fun w₁ _ w₂ _ h => add_left_cancel h]
          simp
      _ ≤ ∑ b ∈ B, Gc (b - a) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun b _ _ => Gc_nonneg _
  calc (2 * R + 1 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, Gc z
      = ∑ _a ∈ boxFinset 4 R, ∑ z ∈ boxFinset 4 R, Gc z := by
        rw [Finset.sum_const, nsmul_eq_mul, boxFinset_card]
        push_cast; ring
    _ ≤ ∑ a ∈ boxFinset 4 R, ∑ b ∈ B, Gc (b - a) := Finset.sum_le_sum hinner
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, Gc (b - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
          Finset.sum_nonneg fun b _ => Gc_nonneg _

/-- **Named input 1 (improved tree diagram, infinite volume).** On `L`-separated quadruples of
the block `B_{2R}`, `-U₄ ≤ (2/M_R) T`. With `M ≡ 1` this is the proved infinite-volume
Aizenman bound (`infVol4ImprovedTreeDiagram_one`); the content is `M_R → ∞`. -/
def InfVol4ImprovedTreeDiagram (L : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    Separated4 (fun a b : {v // v ∈ boxFinset 4 (2 * R)} => supDist a.1 b.1) (L R)
        x₁ x₂ x₃ x₄ →
      -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1 ≤ (2 / M R) * ivTree x₁.1 x₂.1 x₃.1 x₄.1

/-- The `M ≡ 1` case of `InfVol4ImprovedTreeDiagram` holds (infinite-volume Aizenman bound). -/
theorem infVol4ImprovedTreeDiagram_one (L : ℕ → ℕ) :
    InfVol4ImprovedTreeDiagram L (fun _ => 1) :=
  Eventually.of_forall fun _ x₁ x₂ x₃ x₄ _ => by
    simpa using (neg_ivUrsell4_bounds x₁.1 x₂.1 x₃.1 x₄.1).2

/-- **Named input 2 (quadratic growth of the critical ball susceptibility).**
`χ_R = Σ_{z ∈ B_R} G(z) ≥ c R²` for `R ≥ 1`. The matching upper bound `χ_R ≤ C (2R+1)²` is the
proved infrared bound `critical_ising_ball_susceptibility_le_dim_ge_three`. -/
def InfVol4BallSusceptibilityLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * (R : ℝ) ^ 2 ≤ ∑ z ∈ boxFinset 4 R, Gc z

/-- **Headline (infinite-volume route, no free-boundary comparison):** under
`InfVol4ImprovedTreeDiagram L M` with `L_R / R → 0`, `M_R → ∞`, and
`InfVol4BallSusceptibilityLowerBound`, the normalised Wick deviation of the block spin
`T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0`:
`(3 m₂² - m₄) / m₂² → 0`, and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero (L : ℕ → ℕ) (M : ℕ → ℝ)
    (hT : InfVol4ImprovedTreeDiagram L M) (hχ : InfVol4BallSusceptibilityLowerBound)
    (hL : Tendsto (fun R : ℕ => (L R : ℝ) / R) atTop (nhds 0))
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨Kb, hKb, hballG⟩ := Gc_ball_le
  obtain ⟨α, β, hα, hβ, hK⟩ := ivRow_power_sum_le
  obtain ⟨c, hc, hχR⟩ := hχ
  set K3 := 256 * α ^ 3 + 40000 / 3 * β ^ 3 with hK3def
  set K4 := 256 * α ^ 4 + 40000 / 3 * β ^ 4 with hK4def
  have hK3 : 0 ≤ K3 := by positivity
  have hK4 : 0 ≤ K4 := by positivity
  have hm2 : ∀ R : ℕ, 1 ≤ R → c / 9 * (2 * R + 1 : ℝ) ^ 6 ≤ ivBlockM2 R := by
    intro R hR
    have h1 := ivBlockM2_ge R
    have h2 := hχR R hR
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h3 : (2 * R + 1 : ℝ) ^ 2 ≤ 9 * (R : ℝ) ^ 2 := by nlinarith
    calc c / 9 * (2 * R + 1 : ℝ) ^ 6 = (2 * R + 1 : ℝ) ^ 4 * (c / 9 * (2 * R + 1 : ℝ) ^ 2) := by
          ring
      _ ≤ (2 * R + 1 : ℝ) ^ 4 * (c * (R : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ (2 * R + 1 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 R, Gc z :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1
  have hD : ∀ᶠ R in atTop, 0 ≤ 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ∧
      3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤
        (2 / M R) * (K4 * ((2 * R + 1 : ℝ) ^ 4 * ((2 * R + 1 : ℝ) ^ 2) ^ 4)) +
          12 * (Kb * (2 * L R + 1 : ℝ) ^ 2) *
            (K3 * ((2 * R + 1 : ℝ) ^ 4 * ((2 * R + 1 : ℝ) ^ 2) ^ 3)) := by
    filter_upwards [hT, eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with R hTR hR hMR
    rw [ivBlock_cumulant_eq R]
    refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).1, ?_⟩
    have hnn : ∀ p : ℕ, 0 ≤ fun u => ivRow R u ^ p := fun p u => pow_nonneg (ivRow_nonneg R u) p
    have hs4 := summable_of_sum_le (hnn 4) (hK 4 (by norm_num) R hR)
    have hs3 := summable_of_sum_le (hnn 3) (hK 3 (by norm_num) R hR)
    have ht4 := Real.tsum_le_of_sum_le (hnn 4) (hK 4 (by norm_num) R hR)
    have ht3 := Real.tsum_le_of_sum_le (hnn 3) (hK 3 (by norm_num) R hR)
    have hMpos : 0 < M R := by linarith
    refine (iv_block_cumulant_le R (L R) hMpos hTR (ivRow_ball hballG R (L R)) hs4 hs3).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left ht4 (by positivity))
      (mul_le_mul_of_nonneg_left ht3 (by positivity))
  have hΦ : Tendsto (fun R : ℕ => 81 / c ^ 2 * ((2 / M R) * K4 +
      12 * Kb * K3 * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2))) atTop (nhds 0) := by
    have h1 : Tendsto (fun R => 2 / M R) atTop (nhds 0) := tendsto_const_nhds.div_atTop hM
    have h2 := full_rate_tendsto_zero L hL
    have := ((h1.mul_const K4).add (h2.const_mul (12 * Kb * K3))).const_mul (81 / c ^ 2)
    simpa using this
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ ?_ ?_, ?_⟩
  · filter_upwards [hD] with R hDR
    exact div_nonneg hDR.1 (sq_nonneg _)
  · filter_upwards [hD, eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with R hDR hR hMR
    have hr : (0 : ℝ) < 2 * R + 1 := by positivity
    have hm := hm2 R hR
    have hmpos : 0 < c / 9 * (2 * R + 1 : ℝ) ^ 6 := by positivity
    have hMpos : 0 < M R := by linarith
    have hΦ0 : 0 ≤ 81 / c ^ 2 * ((2 / M R) * K4 +
        12 * Kb * K3 * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2)) := by positivity
    rw [div_le_iff₀ (by have := hmpos.trans_le hm; positivity)]
    calc 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤ _ := hDR.2
      _ = 81 / c ^ 2 * ((2 / M R) * K4 +
            12 * Kb * K3 * ((2 * (L R : ℝ) + 1) ^ 2 / (2 * R + 1) ^ 2)) *
            (c / 9 * (2 * R + 1 : ℝ) ^ 6) ^ 2 := by
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmpos.le hm 2) hΦ0
  · refine tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop 1] with R hR; exact hm2 R hR) ?_
    have hlin : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact ((tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp hlin).const_mul_atTop
      (by positivity)

end Headline

end Triviality
end Ising
end StatMech
