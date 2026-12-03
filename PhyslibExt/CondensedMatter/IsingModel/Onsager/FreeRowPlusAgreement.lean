/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowThermodynamicLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CriticalMagnetizationZero
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.FreeFKMixingAndNoPercolation
public import PhyslibExt.CondensedMatter.IsingModel.PressureSurfaceVolume
public import PhyslibExt.StatisticalMechanics.RandomCluster.FKGeneralQTranslation

/-!
# Free and plus nearest-neighbour correlations agree above `β_c` in two dimensions

This file proves that, above Onsager's critical point `β_c` in two dimensions, the free and
wired `q = 2` random-cluster measures on `ℤ²` coincide, and hence that the free and plus Ising
states have the same nearest-neighbour correlations. It then reduces the free–plus row agreement
`FreeRowPlusAgreement β` of `TorusRowThermodynamicLimit` (packet P42-C2d-2) to one named `Prop`,
the wired Edwards–Sokal two-point bound `PlusRowWiredConnBound β`, which carries no Onsager input.

The argument is Lebowitz's (1977), run without derivatives of finite-volume pressures:

* Jensen's inequality gives, for a box `Λ`, `log Z(β + t) - log Z(β) ≥ t ∑_{e} ⟨σ_e⟩_β`.
  Applied to the plus box at `+δ` and the free box at `-δ`, it bounds `δ` times the
  plus-minus-free nearest-neighbour difference by the sum of two pressure differences.
* The finite boxes sandwich the infinite-volume states (FK monotonicity), and the edge marginals of
  the free/wired random-cluster measures are `p (1 + ⟨σ_xσ_y⟩) / 2`; translation invariance makes
  the gap the same on every bond of a direction.
* The free box pressure differs from Onsager's torus pressure (`L = 2k + 5`) by a surface term, so
  the box pressure differences converge to those of `ons_pressure`. The result is
  `δ (2 / (9p)) (g₀ + g₁) ≤ f(β + δ) + f(β - δ) - 2 f(β)`.
* Onsager's pressure is differentiable for `β > β_c`, so dividing by `δ → 0⁺` gives `g₀ = g₁ = 0`.
  Equal nearest-neighbour marginals then give `φ⁰ = φ¹` by the Strassen-coupling argument of
  Aizenman–Duminil-Copin–Sidoravicius (2015).

## Main results

- `StatMech.Onsager.frp_freeIV_eq_wiredIV` : `φ⁰_{p,2} = φ¹_{p,2}` on `ℤ²` for `β > β_c`
- `StatMech.Onsager.frp_nn_free_eq_plus` : free and plus nearest-neighbour correlations agree
- `StatMech.Onsager.freeRowPlusAgreement_of_plusRowWiredConnBound` : `FreeRowPlusAgreement β`
  from `PlusRowWiredConnBound β`
- `StatMech.Onsager.ising2D_magnetization_eq_yang_of_plusRowWiredConnBound` : Yang's formula
  from `PlusRowWiredConnBound β` and `TorusPfaffianToeplitzLimit β`

## References

- J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977).
- M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015).
- R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace StatMech.Onsager

open StatMech.Lattice StatMech.ConfigSpace StatMech.Percolation
open StatMech.FK StatMech.Potts StatMech.Ising StatMech.IsingFK
open StatMech.Sharpness StatMech.Sharpness.InterfaceFreeEnergyUpper
open StatMech.Ising.Criticality

/-! ## A. Edge marginals of the random-cluster measures as nearest-neighbour correlations -/

section EdgeMarginals

variable {d : ℕ}

lemma frp_pottsProb_isingBond_eq_freeMeasure (d n : ℕ) (β : ℝ)
    {x y : Site d} (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    (∑ σ : boxVerts d n → Fin 2,
        Potts.pottsProb (boxGraph d n) 2 (2 * β) 1 σ *
          isingBond σ s(⟨x, hx⟩, ⟨y, hy⟩)) =
      ∫ s, spinProd ({x, y} : Finset (Site d)) s
        ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  let eB : ({z // z ∈ box d n} → Bool) ≃ (boxVerts d n → Fin 2) :=
    { toFun := fun τ v => bToF (τ v)
      invFun := fun σ v => fToB (σ v)
      left_inv := fun τ => by funext v; exact hbx_fToB_bToF (τ v)
      right_inv := fun σ => by funext v; exact hbx_bToF_fToB (σ v) }
  have hbond_eq : ∀ (τ : {z // z ∈ box d n} → Bool) (eb : Sym2 (boxVerts d n)),
      isingBond (eB τ) eb = bond (glue (minusField d) τ) (edgeIncl d n eb) := by
    intro τ eb
    induction eb using Sym2.inductionOn with
    | _ u v =>
      simp only [isingBond_mk, edgeIncl, Sym2.map_mk, bond_mk, eB, Equiv.coe_fn_mk,
        isingSpin_bToF, spin, glue_mem _ _ u.2, glue_mem _ _ v.2]
  have himg_eq :
      Finset.image (edgeIncl d n) (boxGraph d n).edgeFinset = bondFinsetInternal d n := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [hbx_mem_image_edgeIncl_iff]
      unfold bondFinsetInternal bondPairsInternal
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Ising.mem_boxFinset,
        Prod.exists]
      constructor
      · rintro ⟨ha, hb, hadj⟩
        exact ⟨a, b, ⟨⟨ha, hb⟩, hadj⟩, rfl⟩
      · rintro ⟨u, v, ⟨⟨hu, hv⟩, hadj⟩, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv, hadj⟩
        · exact ⟨hv, hu, hadj.symm⟩
  have hwt_eq : ∀ τ : {z // z ∈ box d n} → Bool,
      Potts.pottsWeight (boxGraph d n) (2 * β) 1 (eB τ) =
        Real.exp (β * (boxGraph d n).edgeFinset.card) *
          fvWeight (minusField d) n (bondFinsetInternal d n) β 0 τ := by
    intro τ
    unfold Potts.pottsWeight fvWeight fvEnergy
    rw [agreement_eq_isingBondSum, ← Real.exp_add]
    have hsum_eq :
        (∑ eb ∈ (boxGraph d n).edgeFinset, isingBond (eB τ) eb) =
          ∑ e ∈ bondFinsetInternal d n, bond (glue (minusField d) τ) e := by
      rw [← himg_eq, Finset.sum_image (edgeIncl_injective d n).injOn]
      exact Finset.sum_congr rfl fun eb _ => hbond_eq τ eb
    rw [hsum_eq]
    congr 1; ring
  set C : ℝ := Real.exp (β * (boxGraph d n).edgeFinset.card)
  have hC : C ≠ 0 := (Real.exp_pos _).ne'
  have hZ : Potts.pottsZ (boxGraph d n) 2 (2 * β) 1 =
      C * fvZ (minusField d) n (bondFinsetInternal d n) β 0 := by
    unfold Potts.pottsZ fvZ
    rw [← eB.sum_comp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => hwt_eq τ
  have hnum :
      (∑ σ : boxVerts d n → Fin 2,
          Potts.pottsWeight (boxGraph d n) (2 * β) 1 σ *
            isingBond σ s(⟨x, hx⟩, ⟨y, hy⟩)) =
        C * ∑ τ : {z // z ∈ box d n} → Bool,
          fvWeight (minusField d) n (bondFinsetInternal d n) β 0 τ *
            spinProd ({x, y} : Finset (Site d)) (glue (minusField d) τ) := by
    rw [← eB.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hwt_eq τ, hbond_eq τ s(⟨x, hx⟩, ⟨y, hy⟩)]
    have hsp : bond (glue (minusField d) τ) (edgeIncl d n s(⟨x, hx⟩, ⟨y, hy⟩)) =
        spinProd ({x, y} : Finset (Site d)) (glue (minusField d) τ) := by
      simp [edgeIncl, bond_mk, spinProd, Finset.prod_pair hxy]
    rw [hsp]; ring
  have hL :
      (∑ σ : boxVerts d n → Fin 2,
          Potts.pottsProb (boxGraph d n) 2 (2 * β) 1 σ *
            isingBond σ s(⟨x, hx⟩, ⟨y, hy⟩)) =
        ∑ τ : {z // z ∈ box d n} → Bool,
          fvProb (minusField d) n (bondFinsetInternal d n) β 0 τ *
            spinProd ({x, y} : Finset (Site d)) (glue (minusField d) τ) := by
    unfold Potts.pottsProb fvProb
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hnum, hZ, mul_div_mul_left _ _ hC]
  rw [hL]
  unfold freeMeasure fvProbabilityMeasure
  simp only [ProbabilityMeasure.coe_mk]
  rw [fvMeasure, MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MeasureTheory.integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (fvProb_nonneg _ _ _ _ _ _)]
  · intro τ _
    refine Integrable.smul_measure ?_ (by simp)
    have hcont : Continuous (fun s : ConfigSpace (Site d) =>
        spinProd ({x, y} : Finset (Site d)) s) := by
      simp_rw [spinProd, Finset.prod_pair hxy]
      exact (continuous_spin_apply x).mul (continuous_spin_apply y)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma frp_pottsProbWired_isingBond_eq_plusMeasure (d n : ℕ) (β : ℝ)
    {x y : Site d} (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    (∑ σ : boxVerts d (n + 1) → Fin 2,
        pottsProbWired (boxGraph d (n + 1)) (boxBoundary d (n + 1)) 2 (0 : Fin 2) (2 * β) 1 σ *
          isingBond σ s(⟨x, box_subset_succ d n hx⟩, ⟨y, box_subset_succ d n hy⟩)) =
      ∫ s, spinProd ({x, y} : Finset (Site d)) s
        ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  classical
  set G := boxGraph d (n + 1)
  set bdry := boxBoundary d (n + 1)
  let ux : boxVerts d (n + 1) := ⟨x, box_subset_succ d n hx⟩
  let uy : boxVerts d (n + 1) := ⟨y, box_subset_succ d n hy⟩
  set C₁ : ℝ := Real.exp (β * G.edgeFinset.card)
  set C₂ : ℝ := Real.exp (β * ((Finset.image (edgeIncl d (n + 1)) G.edgeFinset)
      \ bondFinsetTouch d n).card)
  have hC₁ : C₁ ≠ 0 := (Real.exp_pos _).ne'
  have hC₂ : C₂ ≠ 0 := (Real.exp_pos _).ne'
  have hZ1 : pottsZWired G bdry 2 (0 : Fin 2) (2 * β) 1 = C₁ * isingWiredZ G bdry β := by
    unfold pottsZWired isingWiredZ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => pottsWeightWired_eq_isingWiredWeight G bdry β σ
  have hZ2 : isingWiredZ G bdry β = C₂ * fvZ (plusField d) n (bondFinsetTouch d n) β 0 := by
    unfold isingWiredZ fvZ
    rw [hbx_sum_reindex d n
      (fun σ => isingWiredWeight G bdry β σ)
      (fun σ hσ => by simp only [isingWiredWeight, bdry, ite_eq_right hσ]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => hbx_isingWiredWeight_latToBox d n β τ
  have hnum1 :
      (∑ σ : boxVerts d (n + 1) → Fin 2,
          pottsWeightWired G bdry (0 : Fin 2) (2 * β) 1 σ * isingBond σ s(ux, uy)) =
        C₁ * ∑ σ : boxVerts d (n + 1) → Fin 2,
          isingWiredWeight G bdry β σ * isingBond σ s(ux, uy) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pottsWeightWired_eq_isingWiredWeight G bdry β σ]; ring
  have hnum2 :
      (∑ σ : boxVerts d (n + 1) → Fin 2,
          isingWiredWeight G bdry β σ * isingBond σ s(ux, uy)) =
        C₂ * ∑ τ : {z // z ∈ box d n} → Bool,
          fvWeight (plusField d) n (bondFinsetTouch d n) β 0 τ *
            spinProd ({x, y} : Finset (Site d)) (glue (plusField d) τ) := by
    rw [hbx_sum_reindex d n
      (fun σ => isingWiredWeight G bdry β σ * isingBond σ s(ux, uy))
      (fun σ hσ => by simp only [isingWiredWeight, bdry, ite_eq_right hσ, zero_mul]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hbx_isingWiredWeight_latToBox d n β τ, hbx_isingBond_latToBox_eq d n τ s(ux, uy)]
    have hsp : bond (glue (plusField d) τ) (edgeIncl d (n + 1) s(ux, uy)) =
        spinProd ({x, y} : Finset (Site d)) (glue (plusField d) τ) := by
      simp [edgeIncl, ux, uy, bond_mk, spinProd, Finset.prod_pair hxy]
    rw [hsp]; ring
  have hL :
      (∑ σ : boxVerts d (n + 1) → Fin 2,
          pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * isingBond σ s(ux, uy)) =
        ∑ τ : {z // z ∈ box d n} → Bool,
          fvProb (plusField d) n (bondFinsetTouch d n) β 0 τ *
            spinProd ({x, y} : Finset (Site d)) (glue (plusField d) τ) := by
    unfold pottsProbWired fvProb
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hnum1, hZ1, mul_div_mul_left _ _ hC₁, hnum2, hZ2, mul_div_mul_left _ _ hC₂]
  rw [hL]
  unfold plusMeasure fvProbabilityMeasure
  simp only [ProbabilityMeasure.coe_mk]
  rw [fvMeasure, MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MeasureTheory.integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (fvProb_nonneg _ _ _ _ _ _)]
  · intro τ _
    refine Integrable.smul_measure ?_ (by simp)
    have hcont : Continuous (fun s : ConfigSpace (Site d) =>
        spinProd ({x, y} : Finset (Site d)) s) := by
      simp_rw [spinProd, Finset.prod_pair hxy]
      exact (continuous_spin_apply x).mul (continuous_spin_apply y)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


/-- An edge-open event of `ℤ^d` read inside a box containing both endpoints. -/
lemma frp_edgeOpen_eq_boxRestrict (N : ℕ) {x y : Site d} (hx : x ∈ box d N) (hy : y ∈ box d N) :
    {ω : ConfigSpace (Sym2 (Site d)) | ω s(x, y) = true} =
      boxRestrict d N ⁻¹' boxEdgeOpenEvent d N s(⟨x, hx⟩, ⟨y, hy⟩) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, boxRestrict, boxEdgeOpenEvent, edgeIncl,
    Sym2.map_mk]

/-- Free box random-cluster edge marginal = free box Ising nearest-neighbour correlation. -/
lemma frp_freeFinite_edge (m : ℕ) {β : ℝ} (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    {x y : Site d} (hx : x ∈ box d m) (hy : y ∈ box d m) (hadj : (hypercubicLattice d).Adj x y) :
    (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true} =
      pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeMeasure d m β 0 : Measure (ConfigSpace (Site d)))) / 2 := by
  have hmem : (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 (boxVerts d m)) ∈ (boxGraph d m).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr hadj
  have hincl : edgeIncl d m s(⟨x, hx⟩, ⟨y, hy⟩) = s(x, y) := rfl
  rw [← hincl, freeFiniteMeasure_edgeOpen_eq_sum, fkProb_edge_open_eq_potts _ hmem,
    frp_pottsProb_isingBond_eq_freeMeasure d m β hx hy hadj.ne]

/-- Wired box random-cluster edge marginal = plus box Ising nearest-neighbour correlation. -/
lemma frp_wiredFinite_edge (m : ℕ) (hd : 1 ≤ d) {β : ℝ} (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {x y : Site d} (hx : x ∈ box d m) (hy : y ∈ box d m)
    (hadj : (hypercubicLattice d).Adj x y) :
    (wiredFiniteMeasure d (m + 1) hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true} =
      pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusMeasure d m β 0 : Measure (ConfigSpace (Site d)))) / 2 := by
  have hmem : (s(⟨x, box_subset_succ d m hx⟩, ⟨y, box_subset_succ d m hy⟩) :
      Sym2 (boxVerts d (m + 1))) ∈ (boxGraph d (m + 1)).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr hadj
  obtain ⟨v₀, hv₀⟩ := boxBoundary_nonempty d (m + 1) hd (by omega)
  have hincl : edgeIncl d (m + 1) s(⟨x, box_subset_succ d m hx⟩, ⟨y, box_subset_succ d m hy⟩) =
      s(x, y) := rfl
  rw [← hincl, wiredFiniteMeasure_edgeOpen_eq_sum,
    wiredFkProb_edge_open_eq_pottsWired _ _ hv₀ hmem,
    frp_pottsProbWired_isingBond_eq_plusMeasure d m β hx hy hadj.ne]

/-- Free infinite-volume random-cluster edge marginal = free-state nearest-neighbour correlation. -/
lemma frp_freeIV_edge {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1)
    {x y : Site d} (hadj : (hypercubicLattice d).Adj x y) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true} =
      pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) / 2 := by
  obtain ⟨N, hN⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
  have hxN : x ∈ box d N := hN (by simp)
  have hyN : y ∈ box d N := hN (by simp)
  have hlim := fk_free_infinite_measure N hp hp1
    (boxEdgeOpenEvent_isIncreasing d N s(⟨x, hxN⟩, ⟨y, hyN⟩))
  rw [← frp_edgeOpen_eq_boxRestrict N hxN hyN] at hlim
  have hval : Tendsto (fun m =>
      (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true}) atTop
      (𝓝 (pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) / 2)) := by
    have hrhs := (((tendsto_const_nhds (x := (1 : ℝ))).add
      (freeMeasure_spinProd_tendsto hβ {x, y})).const_mul (pOfBeta β)).div_const 2
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (frp_freeFinite_edge m hp hp1 (box_mono d hm hxN) (box_mono d hm hyN) hadj).symm
  exact tendsto_nhds_unique hlim hval

/-- Wired infinite-volume random-cluster edge marginal = plus-state nearest-neighbour
correlation. -/
lemma frp_wiredIV_edge (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {x y : Site d} (hadj : (hypercubicLattice d).Adj x y) :
    (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true} =
      pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d)))) / 2 := by
  obtain ⟨N, hN⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
  have hxN : x ∈ box d N := hN (by simp)
  have hyN : y ∈ box d N := hN (by simp)
  have hlim := fk_wired_infinite_measure N hp hp1
    (boxEdgeOpenEvent_isIncreasing d N s(⟨x, hxN⟩, ⟨y, hyN⟩))
  rw [← frp_edgeOpen_eq_boxRestrict N hxN hyN] at hlim
  have hval : Tendsto (fun m =>
      (wiredFiniteMeasure d (m + 1) hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true}) atTop
      (𝓝 (pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d)))) / 2)) := by
    have hrhs := (((tendsto_const_nhds (x := (1 : ℝ))).add
      (plusMeasure_spinProd_tendsto hβ {x, y})).const_mul (pOfBeta β)).div_const 2
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (frp_wiredFinite_edge m hd hp hp1 (box_mono d hm hxN) (box_mono d hm hyN) hadj).symm
  exact tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) hval

/-- Free box nearest-neighbour correlations are below the free-state ones. -/
lemma frp_freeMeasure_le_freeState {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {m : ℕ} {x y : Site d} (hx : x ∈ box d m) (hy : y ∈ box d m)
    (hadj : (hypercubicLattice d).Adj x y) :
    ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeMeasure d m β 0 : Measure (ConfigSpace (Site d))) ≤
      ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) := by
  have hS := boxEdgeOpenEvent_isIncreasing d m s(⟨x, hx⟩, ⟨y, hy⟩)
  have hmono := fkFreeLimit_monotone m hp hp1 hS
  have hlim := (fk_free_infinite_measure m hp hp1 hS).comp
    (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩ :
      Tendsto (fun k : ℕ => m + k) atTop atTop)
  have h0 := hmono.ge_of_tendsto hlim 0
  simp only [add_zero] at h0
  rw [← frp_edgeOpen_eq_boxRestrict m hx hy, frp_freeFinite_edge m hp hp1 hx hy hadj,
    frp_freeIV_edge hβ hp hp1 hadj] at h0
  have := hp
  nlinarith

/-- Plus box nearest-neighbour correlations are above the plus-state ones. -/
lemma frp_plusState_le_plusMeasure (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) {m : ℕ} {x y : Site d} (hx : x ∈ box d m) (hy : y ∈ box d m)
    (hadj : (hypercubicLattice d).Adj x y) :
    ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusState d β 0 : Measure (ConfigSpace (Site d))) ≤
      ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
        ∂(plusMeasure d m β 0 : Measure (ConfigSpace (Site d))) := by
  have hx' := box_subset_succ d m hx
  have hy' := box_subset_succ d m hy
  have hS := boxEdgeOpenEvent_isIncreasing d (m + 1) s(⟨x, hx'⟩, ⟨y, hy'⟩)
  have hanti := fkWiredLimit_antitone (m + 1) hp hp1 hS
  have hlim := (fk_wired_infinite_measure (m + 1) hp hp1 hS).comp
    (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩ :
      Tendsto (fun k : ℕ => m + 1 + k) atTop atTop)
  have h0 := hanti.le_of_tendsto hlim 0
  simp only [add_zero] at h0
  rw [← frp_edgeOpen_eq_boxRestrict (m + 1) hx' hy', frp_wiredFinite_edge m hd hp hp1 hx hy hadj,
    frp_wiredIV_edge hd hβ hp hp1 hadj] at h0
  have := hp
  nlinarith

/-- The free infinite-volume measure gives an edge at most the wired probability of being open. -/
lemma frp_freeIV_edge_le_wiredIV {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (e : Sym2 (Site d)) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} ≤
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨N, hN⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
    have hxN : x ∈ box d N := hN (by simp)
    have hyN : y ∈ box d N := hN (by simp)
    rw [frp_edgeOpen_eq_boxRestrict N hxN hyN]
    exact (mvl_infiniteVolume_extremal N hp hp1
      (boxEdgeOpenEvent_isIncreasing d N s(⟨x, hxN⟩, ⟨y, hyN⟩))).2.2

/-- Shift invariance of an edge marginal under a translation-invariant measure. -/
lemma frp_edge_shift (μ : Measure (ConfigSpace (Sym2 (Site d))))
    (hμ : ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d)) μ)
    (g : Multiplicative (Site d)) (e : Sym2 (Site d)) :
    μ.real {ω | ω (g • e) = true} = μ.real {ω | ω e = true} := by
  have hpre : (shift g⁻¹ : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d))) ⁻¹'
      {ω | ω e = true} = {ω | ω (g • e) = true} := by
    ext ω; simp [shift_apply]
  have hmeas : MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | ω e = true} := by
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω e) ⁻¹' {true})
    exact (measurable_pi_apply _) MeasurableSet.of_discrete
  rw [← hpre, measureReal_def, measureReal_def, (hμ g⁻¹).measure_preimage hmeas.nullMeasurableSet]

end EdgeMarginals

/-! ## B. Equal nearest-neighbour edge marginals force `φ⁰ = φ¹` -/

section FKEquality

variable {d : ℕ}

/-- If the free and wired infinite-volume `q = 2` random-cluster measures give every
nearest-neighbour edge the same probability of being open, they are equal (Strassen coupling,
as in ADCS 2015). -/
theorem frp_freeIV_eq_wiredIV_of_edge {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hnn : ∀ x y : Site d, (hypercubicLattice d).Adj x y →
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true} =
        (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω s(x, y) = true}) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))) =
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site d)))) := by
  classical
  have hdom : ∀ (F : Finset (Sym2 (Site d))) (B : Set (ConfigSpace F)), IsUpperSet B →
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        ((Finset.restrict F : ConfigSpace (Sym2 (Site d)) → ConfigSpace F) ⁻¹' B) ≤
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        ((Finset.restrict F : ConfigSpace (Sym2 (Site d)) → ConfigSpace F) ⁻¹' B) := by
    intro F B hBinc
    let verts : Finset (Site d) := F.biUnion fun e => e.toFinset
    obtain ⟨N, hN⟩ := finite_subset_box (verts : Set (Site d)) verts.finite_toSet
    have hF_in : ∀ e ∈ F, ∃ eb : Sym2 (boxVerts d N), edgeIncl d N eb = e := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have ha : a ∈ box d N := hN (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩)
        have hb : b ∈ box d N := hN (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    let S : Set (ConfigSpace (Sym2 (boxVerts d N))) :=
      {τ | (fun e : ↥F => τ (hF_in e.1 e.2).choose) ∈ B}
    have hSinc : IsIncreasing S := by
      intro τ₁ τ₂ hle h1
      exact hBinc (fun e => hle (hF_in e.1 e.2).choose) h1
    have hpre : Finset.restrict F ⁻¹' B = boxRestrict d N ⁻¹' S := by
      ext ω
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, boxRestrict]
      have heq : (fun e : ↥F => ω (edgeIncl d N (hF_in e.1 e.2).choose)) =
          Finset.restrict F ω := by
        funext e
        rw [(hF_in e.1 e.2).choose_spec]
        rfl
      rw [heq]
    rw [hpre]
    exact (mvl_infiniteVolume_extremal N hp hp1 hSinc).2.2
  have hmarg : ∀ e : Sym2 (Site d),
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} =
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hadj : (hypercubicLattice d).Adj x y
      · exact hnn x y hadj
      obtain ⟨N, hN⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
      have hxN : x ∈ box d N := hN (by simp)
      have hyN : y ∈ box d N := hN (by simp)
      let ebN : Sym2 (boxVerts d N) := s(⟨x, hxN⟩, ⟨y, hyN⟩)
      have hev := frp_edgeOpen_eq_boxRestrict N hxN hyN
      rw [hev]
      have hfree_lim := fk_free_infinite_measure N hp hp1 (boxEdgeOpenEvent_isIncreasing d N ebN)
      have hwired_lim :=
        fk_wired_infinite_measure N hp hp1 (boxEdgeOpenEvent_isIncreasing d N ebN)
      have hfree_half : Tendsto (fun m =>
          (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N ebN)) atTop (𝓝 (1 / 2 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        have hxm : x ∈ box d m := box_mono d hm hxN
        have hym : y ∈ box d m := box_mono d hm hyN
        let ebm : Sym2 (boxVerts d m) := s(⟨x, hxm⟩, ⟨y, hym⟩)
        have hnotmem : ebm ∉ (boxGraph d m).edgeFinset := fun h =>
          hadj (SimpleGraph.mem_edgeFinset.mp h)
        rw [← hev]
        have hincl : edgeIncl d m ebm = s(x, y) := rfl
        rw [← hincl, freeFiniteMeasure_edgeOpen_eq_sum,
          fkProb_nonEdge_open_eq_half _ hp hp1 (by norm_num) hnotmem]
      have hwired_half : Tendsto (fun m =>
          (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
            (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N ebN)) atTop (𝓝 (1 / 2 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        have hxm : x ∈ box d m := box_mono d hm hxN
        have hym : y ∈ box d m := box_mono d hm hyN
        let ebm : Sym2 (boxVerts d m) := s(⟨x, hxm⟩, ⟨y, hym⟩)
        have hnotmem : ebm ∉ (boxGraph d m).edgeFinset := fun h =>
          hadj (SimpleGraph.mem_edgeFinset.mp h)
        rw [← hev]
        have hincl : edgeIncl d m ebm = s(x, y) := rfl
        rw [← hincl, wiredFiniteMeasure_edgeOpen_eq_sum,
          wiredFkProb_nonEdge_open_eq_half _ _ hp hp1 (by norm_num) hnotmem]
      rw [tendsto_nhds_unique hfree_lim hfree_half, tendsto_nhds_unique hwired_lim hwired_half]
  exact infiniteMeasure_eq_of_cylinderDom_of_edgeMarg_eq _ _ hdom hmarg

end FKEquality

/-! ## C. Jensen's inequality for a finite Gibbs sum -/

section Jensen

/-- **Jensen.** `log Z(b + t) - log Z(b) ≥ t ⟨E⟩_b` for `Z(b) = ∑_s exp (b E_s)`. -/
lemma frp_log_sum_exp_sub_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (b t : ℝ) :
    t * ((∑ s, E s * Real.exp (b * E s)) / ∑ s, Real.exp (b * E s)) ≤
      Real.log (∑ s, Real.exp ((b + t) * E s)) - Real.log (∑ s, Real.exp (b * E s)) := by
  set Zb := ∑ s, Real.exp (b * E s) with hZbdef
  have hZb : 0 < Zb := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  set w : Ω → ℝ := fun s => Real.exp (b * E s) / Zb with hw
  have hw0 : ∀ s ∈ (Finset.univ : Finset Ω), 0 ≤ w s := fun s _ =>
    div_nonneg (Real.exp_pos _).le hZb.le
  have hw1 : ∑ s, w s = 1 := by
    simp only [hw, ← Finset.sum_div]; exact div_self hZb.ne'
  have hJ := convexOn_exp.map_sum_le hw0 hw1 (p := fun s => t * E s)
    (fun s _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have hsplit : ∑ s, Real.exp ((b + t) * E s) = Zb * ∑ s, w s * Real.exp (t * E s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hw]
    rw [add_mul, Real.exp_add]
    field_simp
  have hpos : 0 < ∑ s, w s * Real.exp (t * E s) := lt_of_lt_of_le (Real.exp_pos _) hJ
  rw [hsplit, Real.log_mul hZb.ne' hpos.ne', add_sub_cancel_left]
  have hlog := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hlog
  refine le_trans (le_of_eq ?_) hlog
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hw]
  ring

end Jensen

/-! ## D. Box pressures and their energy densities -/

section BoxPressure

/-- The box energy `∑_{e ∈ B} σ_e` of the inside configuration `τ` glued to `η`. -/
noncomputable def frpBoxEnergy (η : ConfigSpace (Site 2)) (n : ℕ) (B : Finset (Sym2 (Site 2)))
    (τ : {y // y ∈ box 2 n} → Bool) : ℝ :=
  ∑ e ∈ B, bond (glue η τ) e

lemma frp_fvZ_eq (η : ConfigSpace (Site 2)) (n : ℕ) (B : Finset (Sym2 (Site 2))) (β : ℝ) :
    fvZ η n B β 0 = ∑ τ, Real.exp (β * frpBoxEnergy η n B τ) := by
  unfold fvZ frpBoxEnergy
  exact Finset.sum_congr rfl fun τ _ => trl_fvWeight_eq η B β τ

/-- The mean box energy as a sum of bond expectations. -/
lemma frp_sum_integral_bond (η : ConfigSpace (Site 2)) (n : ℕ) (B : Finset (Sym2 (Site 2)))
    (β : ℝ) :
    ∑ e ∈ B, ∫ ω, bond ω e ∂(fvMeasure η n B β 0) =
      (∑ τ, frpBoxEnergy η n B τ * Real.exp (β * frpBoxEnergy η n B τ)) /
        ∑ τ, Real.exp (β * frpBoxEnergy η n B τ) := by
  simp_rw [integral_fvMeasure_eq_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum, fvProb, trl_fvWeight_eq, frp_fvZ_eq]
  unfold frpBoxEnergy
  ring

/-- **Jensen for a box.** `log Z(β + t) - log Z(β) ≥ t ∑_{e ∈ B} ⟨σ_e⟩_β`. -/
lemma frp_box_jensen (η : ConfigSpace (Site 2)) (n : ℕ) (B : Finset (Sym2 (Site 2))) (β t : ℝ) :
    t * ∑ e ∈ B, ∫ ω, bond ω e ∂(fvMeasure η n B β 0) ≤
      Real.log (fvZ η n B (β + t) 0) - Real.log (fvZ η n B β 0) := by
  rw [frp_sum_integral_bond, frp_fvZ_eq, frp_fvZ_eq]
  exact frp_log_sum_exp_sub_ge _ β t

lemma frp_integral_bond_ge (η : ConfigSpace (Site 2)) (n : ℕ) (B : Finset (Sym2 (Site 2)))
    (β : ℝ) (e : Sym2 (Site 2)) : -1 ≤ ∫ ω, bond ω e ∂(fvMeasure η n B β 0) := by
  rw [integral_fvMeasure_eq_sum]
  calc (-1 : ℝ) = ∑ τ, fvProb η n B β 0 τ * (-1) := by
        rw [← Finset.sum_mul, fvProb_sum_eq_one]; ring
    _ ≤ _ := Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
        (neg_le_of_abs_le (bond_abs_le_one _ _)) (fvProb_nonneg _ _ _ _ _ _)

lemma frp_bond_eq_spinProd (ω : ConfigSpace (Site 2)) {x y : Site 2} (hxy : x ≠ y) :
    bond ω s(x, y) = spinProd ({x, y} : Finset (Site 2)) ω := by
  rw [bond_mk, spinProd, Finset.prod_pair hxy]

/-- The free-box pressure `log Z^{free}_{Λ_n}(β) / |Λ_n|` at zero field. -/
noncomputable def frpFreePressure (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (fvZ (minusField 2) n (bondFinsetInternal 2 n) β 0) / ((Ising.boxFinset 2 n).card : ℝ)

/-- The plus-box pressure `log Z^{+}_{Λ_n}(β) / |Λ_n|` at zero field. -/
noncomputable def frpPlusPressure (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (fvZ (plusField 2) n (bondFinsetTouch 2 n) β 0) / ((Ising.boxFinset 2 n).card : ℝ)

end BoxPressure

/-! ## E. Nearest-neighbour bonds of a box -/

section Bonds

/-- The bond from `x` to `x + e_i`. -/
def frpBond (x : Site 2) (i : Fin 2) : Sym2 (Site 2) := s(x, x + Pi.single i (1 : ℤ))

lemma frp_adj_bond (x : Site 2) (i : Fin 2) :
    (hypercubicLattice 2).Adj x (x + Pi.single i (1 : ℤ)) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  fin_cases i <;> simp

lemma frp_bond_mem_box {k : ℕ} {x : Site 2} (hx : x ∈ box 2 k) (i : Fin 2) :
    x + Pi.single i (1 : ℤ) ∈ box 2 (k + 1) := by
  intro j
  have := hx j
  by_cases hij : j = i
  · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]; omega

lemma frp_bond_mem_internal {k : ℕ} {x : Site 2} (hx : x ∈ box 2 k) (i : Fin 2) :
    frpBond x i ∈ bondFinsetInternal 2 (k + 1) := by
  refine Finset.mem_image.mpr ⟨(x, x + Pi.single i (1 : ℤ)), ?_, rfl⟩
  simp only [bondPairsInternal, Finset.mem_filter, Finset.mem_product, Ising.mem_boxFinset]
  exact ⟨⟨box_subset_succ 2 k hx, frp_bond_mem_box hx i⟩, frp_adj_bond x i⟩

lemma frp_bond_injective : Function.Injective (fun p : Site 2 × Fin 2 => frpBond p.1 p.2) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [frpBond, Sym2.eq_iff] at h
  rcases h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · have h2' := add_left_cancel h2
    have hij : i = j := by
      by_contra hne
      have := congrFun h2' i
      simp [Pi.single_eq_of_ne hne] at this
    subst hij; rfl
  · exfalso
    have hs : (Pi.single i (1 : ℤ) : Fin 2 → ℤ) + (Pi.single j (1 : ℤ) : Fin 2 → ℤ) = 0 := by
      have : x + ((Pi.single i (1 : ℤ) : Fin 2 → ℤ) + (Pi.single j (1 : ℤ) : Fin 2 → ℤ)) =
          x + 0 := by rw [add_zero, ← add_assoc, h2, ← h1]
      exact add_left_cancel this
    have := congrFun hs i
    by_cases hij : j = i
    · subst hij; simp at this
    · simp [Pi.single_eq_of_ne (Ne.symm hij)] at this

/-- `Λ_k × {e₁, e₂}` injects into the internal bonds of `Λ_{k+1}`. -/
lemma frp_card_internal_ge (k : ℕ) :
    2 * (Ising.boxFinset 2 k).card ≤ (bondFinsetInternal 2 (k + 1)).card := by
  have hsub : ((Ising.boxFinset 2 k) ×ˢ (Finset.univ : Finset (Fin 2))).image
      (fun p => frpBond p.1 p.2) ⊆ bondFinsetInternal 2 (k + 1) := by
    intro e he
    obtain ⟨⟨x, i⟩, hp, rfl⟩ := Finset.mem_image.mp he
    exact frp_bond_mem_internal (Ising.mem_boxFinset.mp (Finset.mem_product.mp hp).1) i
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ frp_bond_injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at this
  linarith

/-- Every nearest-neighbour pair is a bond `frpBond z i`. -/
lemma frp_exists_bond {x y : Site 2} (h : (hypercubicLattice 2).Adj x y) :
    ∃ z i, s(x, y) = frpBond z i := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at h
  have h0 : x 0 - y 0 = 1 ∨ x 0 - y 0 = -1 ∨ x 0 - y 0 = 0 := by omega
  rcases h0 with h0 | h0 | h0
  · refine ⟨y, 0, ?_⟩
    have h1 : x 1 = y 1 := by rw [h0] at h; simp at h; omega
    rw [frpBond, Sym2.eq_swap]
    congr 1
    funext j; fin_cases j <;> simp <;> omega
  · refine ⟨x, 0, ?_⟩
    have h1 : x 1 = y 1 := by rw [h0] at h; simp at h; omega
    rw [frpBond]
    congr 1
    funext j; fin_cases j <;> simp <;> omega
  · rw [h0] at h
    simp only [Int.natAbs_zero, zero_add] at h
    have h1 : x 1 - y 1 = 1 ∨ x 1 - y 1 = -1 := by omega
    rcases h1 with h1 | h1
    · refine ⟨y, 1, ?_⟩
      rw [frpBond, Sym2.eq_swap]
      congr 1
      funext j; fin_cases j <;> simp <;> omega
    · refine ⟨x, 1, ?_⟩
      rw [frpBond]
      congr 1
      funext j; fin_cases j <;> simp <;> omega

lemma frp_bond_shift (x : Site 2) (i : Fin 2) :
    (Multiplicative.ofAdd x : Multiplicative (Site 2)) • frpBond 0 i = frpBond x i := by
  rw [frpBond, frpBond, smul_sym2_mk]
  congr 1
  · funext j; rw [smul_site_apply]; simp
  · funext j; rw [smul_site_apply]; simp

end Bonds

/-! ## F. The free-box pressure against Onsager's torus pressure -/

section TorusComparison

lemma frp_abs_bond_le_one {V : Type*} (s : ConfigSpace V) (e : Sym2 V) : |bond s e| ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ x y => rw [bond_mk]; unfold spin; split_ifs <;> norm_num

variable {L : ℕ} [Fact (2 < L)] {n : ℕ}

/-- The torus partition function with only the bonds of `Λ_n` is the free-box one, times the
number of configurations of the outside spins. -/
lemma frp_partitionJ_free (hL : 2 * n + 3 ≤ L) (β : ℝ) :
    partitionJ (onsTorusGraph L) β (trlFreeCoupling L n) =
      (Fintype.card ({v // v ∉ trlBoxT L n} → Bool) : ℝ) *
        fvZ (minusField 2) n (bondFinsetInternal 2 n) β 0 := by
  unfold partitionJ boltzmannJ
  rw [trl_sum_of_inside (trlBoxT L n) (trlBoxEquiv hL) _
      (fun τ => Real.exp (β * frpBoxEnergy (minusField 2) n (bondFinsetInternal 2 n) τ))
      (fun τ u => by
        rw [trl_free_energy hL τ _ (fun y hy => trlJoin_emb_of_mem hL τ u hy)]; rfl),
    frp_fvZ_eq]

lemma frp_isingZ_eq_partitionJ (β : ℝ) :
    isingZ (onsTorusGraph L) β 0 = partitionJ (onsTorusGraph L) β (fun _ => 1) := by
  unfold isingZ isingWeight hamiltonian partitionJ boltzmannJ
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [one_mul, zero_mul, sub_zero]
  ring

/-- Deleting the torus bonds outside `Λ_n` moves `log Z` by at most `|β|` per deleted bond. -/
lemma frp_log_partitionJ_sub_le (β : ℝ) :
    |Real.log (partitionJ (onsTorusGraph L) β (fun _ => 1)) -
        Real.log (partitionJ (onsTorusGraph L) β (trlFreeCoupling L n))| ≤
      |β| * (((onsTorusGraph L).edgeFinset \ trlInternal L n).card : ℝ) := by
  have hZ : ∀ J : Sym2 (ZMod L × ZMod L) → ℝ, partitionJ (onsTorusGraph L) β J =
      Ising.Z β (fun s => -∑ e ∈ (onsTorusGraph L).edgeFinset, J e * bond s e) := by
    intro J
    unfold partitionJ boltzmannJ Ising.Z
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ring
  rw [hZ, hZ]
  refine Ising.logZ_dist_le β _ _ _ fun s => ?_
  rw [neg_sub_neg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e ∈ (onsTorusGraph L).edgeFinset, |trlFreeCoupling L n e * bond s e - 1 * bond s e|
      ≤ ∑ e ∈ (onsTorusGraph L).edgeFinset, (if e ∈ trlInternal L n then 0 else 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold trlFreeCoupling
        split_ifs
        · simp
        · simpa using frp_abs_bond_le_one s e
    _ = (((onsTorusGraph L).edgeFinset \ trlInternal L n).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one,
          Finset.sdiff_eq_filter]

/-- The number of torus bonds outside `Λ_{k+1}` on the `(2k+5)`-torus is at most `32 k + 48`. -/
lemma frp_card_outside_le (k : ℕ) [Fact (2 < 2 * k + 5)] :
    (((onsTorusGraph (2 * k + 5)).edgeFinset \ trlInternal (2 * k + 5) (k + 1)).card : ℝ) ≤
      32 * k + 48 := by
  have hL : 2 * (k + 1) + 3 ≤ 2 * k + 5 := by omega
  have hsub : trlInternal (2 * k + 5) (k + 1) ⊆ (onsTorusGraph (2 * k + 5)).edgeFinset :=
    trlInternal_subset
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have himg : (trlInternal (2 * k + 5) (k + 1)).card = (bondFinsetInternal 2 (k + 1)).card := by
    unfold trlInternal
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => ?_
    obtain ⟨a, b, rfl, -, ha, hb⟩ := trl_mem_bondFinsetInternal he₁
    obtain ⟨c, d, rfl, -, hc, hd⟩ := trl_mem_bondFinsetInternal he₂
    refine trl_map_injOn hL ?_ ?_ h
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact trl_box_mono ‹_›
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact trl_box_mono ‹_›
  have hint := frp_card_internal_ge k
  rw [onsTorus_card_edges, himg] at hcard
  rw [psv_volume_card] at hint
  have : (((onsTorusGraph (2 * k + 5)).edgeFinset \ trlInternal (2 * k + 5) (k + 1)).card : ℝ) +
      2 * ((2 * k + 1) ^ 2 : ℕ) ≤ 2 * ((2 * k + 5) ^ 2 : ℕ) := by
    exact_mod_cast (by omega : _ ≤ 2 * (2 * k + 5) ^ 2)
  push_cast at this
  nlinarith

/-- The free-box `log Z` difference against `L²` times the torus pressure difference, `L = 2k+5`. -/
lemma frp_freePressure_torus (k : ℕ) (β₁ β₂ : ℝ) :
    |(Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β₁ 0) -
        Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β₂ 0)) -
      ((2 * k + 5 : ℕ) : ℝ) ^ 2 *
        (ons_torusPressureSeq β₁ (2 * k + 5) - ons_torusPressureSeq β₂ (2 * k + 5))| ≤
      (|β₁| + |β₂|) * (32 * k + 48) := by
  have hL2 : 2 < 2 * k + 5 := by omega
  have : Fact (2 < 2 * k + 5) := ⟨hL2⟩
  have hL : 2 * (k + 1) + 3 ≤ 2 * k + 5 := by omega
  set c : ℝ := (Fintype.card ({v // v ∉ trlBoxT (2 * k + 5) (k + 1)} → Bool) : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact_mod_cast Fintype.card_pos
  have hlogf : ∀ β, Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0) =
      Real.log (partitionJ (onsTorusGraph (2 * k + 5)) β (trlFreeCoupling (2 * k + 5) (k + 1))) -
        Real.log c := by
    intro β
    rw [frp_partitionJ_free hL, Real.log_mul hc.ne' (fvZ_pos _ _ _ _ _).ne']
    ring
  have hLpos : (0 : ℝ) < ((2 * k + 5 : ℕ) : ℝ) := by positivity
  have htor : ∀ β, ((2 * k + 5 : ℕ) : ℝ) ^ 2 * ons_torusPressureSeq β (2 * k + 5) =
      Real.log (partitionJ (onsTorusGraph (2 * k + 5)) β (fun _ => 1)) := by
    intro β
    simp only [ons_torusPressureSeq, hL2, dite_true]
    rw [ons_pressureFinite, onsTorus_card_verts, ons_Z, frp_isingZ_eq_partitionJ]
    push_cast
    field_simp
  have hM := frp_card_outside_le k
  have hd1 := frp_log_partitionJ_sub_le (L := 2 * k + 5) (n := k + 1) β₁
  have hd2 := frp_log_partitionJ_sub_le (L := 2 * k + 5) (n := k + 1) β₂
  rw [hlogf, hlogf, mul_sub, htor, htor]
  have e1 := (mul_le_mul_of_nonneg_left hM (abs_nonneg β₁))
  have e2 := (mul_le_mul_of_nonneg_left hM (abs_nonneg β₂))
  rw [abs_le] at hd1 hd2 ⊢
  constructor <;> nlinarith [hd1.1, hd1.2, hd2.1, hd2.2]

lemma frp_tendsto_inv_lin (C : ℝ) :
    Tendsto (fun k : ℕ => C / (2 * (k : ℝ) + 3)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 3 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))

lemma frp_card_box_succ (k : ℕ) :
    ((Ising.boxFinset 2 (k + 1)).card : ℝ) = (2 * (k : ℝ) + 3) ^ 2 := by
  rw [psv_volume_card]; push_cast; ring

/-- **Free-box pressure differences converge to Onsager's** (`β₁, β₂ ≥ 0`). -/
theorem frp_freePressure_sub_tendsto {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) :
    Tendsto (fun k : ℕ => frpFreePressure (k + 1) β₁ - frpFreePressure (k + 1) β₂) atTop
      (𝓝 (ons_pressure β₁ - ons_pressure β₂)) := by
  have hLk : Tendsto (fun k : ℕ => 2 * k + 5) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have ht := ((ons_free_energy β₁ h₁).comp hLk).sub ((ons_free_energy β₂ h₂).comp hLk)
  have hr : Tendsto (fun k : ℕ => ((2 * k + 5 : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) + 3) ^ 2) atTop
      (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (8 * (k : ℝ) + 16) / (2 * (k : ℝ) + 3) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) (frp_tendsto_inv_lin 8)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 := h0.const_add 1
    rw [add_zero] at h1
    refine h1.congr fun k => ?_
    field_simp
    push_cast
    ring
  set e : ℕ → ℝ := fun k =>
    (Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β₁ 0) -
        Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β₂ 0)) -
      ((2 * k + 5 : ℕ) : ℝ) ^ 2 *
        (ons_torusPressureSeq β₁ (2 * k + 5) - ons_torusPressureSeq β₂ (2 * k + 5)) with he_def
  have he : Tendsto (fun k => e k / (2 * (k : ℝ) + 3) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (frp_tendsto_inv_lin (16 * (|β₁| + |β₂|)))
    have hk : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 3) ^ 2),
      div_le_div_iff₀ (by positivity) hk]
    have hb := frp_freePressure_torus k β₁ β₂
    have hb' : |e k| ≤ 16 * (|β₁| + |β₂|) * (2 * (k : ℝ) + 3) := by
      refine hb.trans (le_of_eq ?_); ring
    have := mul_le_mul_of_nonneg_right hb' hk.le
    nlinarith
  have hmain := (hr.mul ht).add he
  rw [one_mul, add_zero] at hmain
  refine hmain.congr fun k => ?_
  simp only [frpFreePressure, frp_card_box_succ, he_def, Function.comp_apply]
  have hk : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  field_simp
  ring

/-- **Plus-box pressure differences converge to Onsager's** (`β₁, β₂ ≥ 0`). -/
theorem frp_plusPressure_sub_tendsto {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂) :
    Tendsto (fun k : ℕ => frpPlusPressure (k + 1) β₁ - frpPlusPressure (k + 1) β₂) atTop
      (𝓝 (ons_pressure β₁ - ons_pressure β₂)) := by
  have hd : ∀ β, Tendsto (fun k : ℕ => frpPlusPressure (k + 1) β - frpFreePressure (k + 1) β)
      atTop (𝓝 0) := fun β =>
    (psv_plus_free_pressure_indep (d := 2) (by norm_num) β 0).comp (tendsto_add_atTop_nat 1)
  have := ((hd β₁).sub (hd β₂)).add (frp_freePressure_sub_tendsto h₁ h₂)
  rw [sub_zero, zero_add] at this
  refine this.congr fun k => ?_
  ring

end TorusComparison


/-! ## G. Lebowitz: differentiability of Onsager's pressure closes the edge gap -/

section Lebowitz

/-- The gap between the wired and free `q = 2` random-cluster edge marginals on `ℤ²`. -/
noncomputable def frpGap {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (e : Sym2 (Site 2)) : ℝ :=
  (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
      Measure (ConfigSpace (Sym2 (Site 2)))).real {ω | ω e = true} -
    (freeInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
      Measure (ConfigSpace (Sym2 (Site 2)))).real {ω | ω e = true}

lemma frpGap_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (e : Sym2 (Site 2)) :
    0 ≤ frpGap hp hp1 e :=
  sub_nonneg.mpr (frp_freeIV_edge_le_wiredIV hp hp1 e)

lemma frpGap_bond {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (x : Site 2) (i : Fin 2) :
    frpGap hp hp1 (frpBond x i) = frpGap hp hp1 (frpBond 0 i) := by
  have hq : (1 : ℝ) ≤ 2 := one_le_two
  unfold frpGap
  rw [← frp_bond_shift x i,
    frp_edge_shift _ (wiredInfiniteVolume_isTranslationInvariant hp hp1 hq),
    frp_edge_shift _ (freeInfiniteVolume_isTranslationInvariant hp hp1 hq)]

/-- In a box, the plus-minus-free nearest-neighbour difference dominates `(2/p)` times the gap. -/
lemma frp_box_gap {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) {n : ℕ}
    {x y : Site 2} (hx : x ∈ box 2 n) (hy : y ∈ box 2 n) (hadj : (hypercubicLattice 2).Adj x y) :
    2 / pOfBeta β * frpGap hp hp1 s(x, y) ≤
      ∫ ω, bond ω s(x, y) ∂(fvMeasure (plusField 2) n (bondFinsetTouch 2 n) β 0) -
        ∫ ω, bond ω s(x, y) ∂(fvMeasure (minusField 2) n (bondFinsetInternal 2 n) β 0) := by
  have h1 := frp_freeMeasure_le_freeState hβ hp hp1 hx hy hadj
  have h2 := frp_plusState_le_plusMeasure (d := 2) (by norm_num) hβ hp hp1 hx hy hadj
  have hf := frp_freeIV_edge hβ hp hp1 hadj
  have hw := frp_wiredIV_edge (d := 2) (by norm_num) hβ hp hp1 hadj
  simp only [frp_bond_eq_spinProd _ hadj.ne]
  change _ ≤ ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
      ∂(plusMeasure 2 n β 0 : Measure (ConfigSpace (Site 2))) -
    ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
      ∂(freeMeasure 2 n β 0 : Measure (ConfigSpace (Site 2)))
  unfold frpGap
  rw [hf, hw]
  have hpne := hp.ne'
  rw [show 2 / pOfBeta β * (pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(plusState 2 β 0 : Measure (ConfigSpace (Site 2)))) / 2 -
      pOfBeta β * (1 + ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(freeState 2 β 0 : Measure (ConfigSpace (Site 2)))) / 2) =
      (∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(plusState 2 β 0 : Measure (ConfigSpace (Site 2)))) -
      ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(freeState 2 β 0 : Measure (ConfigSpace (Site 2))) by field_simp; ring]
  linarith

/-- The sum of the box differences over the internal bonds of `Λ_{k+1}` dominates
`(2/p) |Λ_k| (g₀ + g₁)`. -/
lemma frp_sum_box_gap {β : ℝ} (hβ : 0 ≤ β) (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) (k : ℕ) :
    2 / pOfBeta β * ((Ising.boxFinset 2 k).card *
        (frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1))) ≤
      ∑ e ∈ bondFinsetInternal 2 (k + 1),
        (∫ ω, bond ω e ∂(fvMeasure (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) β 0) -
          ∫ ω, bond ω e
            ∂(fvMeasure (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0)) := by
  classical
  set S := ((Ising.boxFinset 2 k) ×ˢ (Finset.univ : Finset (Fin 2))).image
    (fun p => frpBond p.1 p.2) with hS
  have hsub : S ⊆ bondFinsetInternal 2 (k + 1) := by
    intro e he
    obtain ⟨⟨x, i⟩, hp', rfl⟩ := Finset.mem_image.mp he
    exact frp_bond_mem_internal (Ising.mem_boxFinset.mp (Finset.mem_product.mp hp').1) i
  have hterm : ∀ e ∈ bondFinsetInternal 2 (k + 1), 2 / pOfBeta β * frpGap hp hp1 e ≤
      ∫ ω, bond ω e ∂(fvMeasure (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) β 0) -
        ∫ ω, bond ω e ∂(fvMeasure (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0) := by
    intro e he
    obtain ⟨a, b, rfl, hadj, ha, hb⟩ := trl_mem_bondFinsetInternal he
    exact frp_box_gap hβ hp hp1 ha hb hadj
  have hpos : 0 ≤ 2 / pOfBeta β := div_nonneg (by norm_num) hp.le
  calc 2 / pOfBeta β * ((Ising.boxFinset 2 k).card *
        (frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1)))
      = ∑ e ∈ S, 2 / pOfBeta β * frpGap hp hp1 e := by
        rw [hS, Finset.sum_image fun a _ b _ h => frp_bond_injective h, Finset.sum_product]
        simp only [Fin.sum_univ_two, frpGap_bond]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
        ring
    _ ≤ ∑ e ∈ bondFinsetInternal 2 (k + 1), 2 / pOfBeta β * frpGap hp hp1 e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
          mul_nonneg hpos (frpGap_nonneg hp hp1 e)
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **One Lebowitz step in a box**: Jensen on both sides. -/
lemma frp_lebowitz_box {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) (k : ℕ) :
    δ * (2 / pOfBeta β * ((Ising.boxFinset 2 k).card *
        (frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1))) -
      ((bondFinsetTouch 2 (k + 1) \ bondFinsetInternal 2 (k + 1)).card : ℝ)) ≤
      (Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) (β + δ) 0) -
          Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) β 0)) +
        (Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) (β - δ) 0) -
          Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0)) := by
  set T := bondFinsetTouch 2 (k + 1)
  set I := bondFinsetInternal 2 (k + 1)
  have hIT : I ⊆ T := bondFinsetInternal_subset_touch _
  have hJp := frp_box_jensen (plusField 2) (k + 1) T β δ
  have hJf := frp_box_jensen (minusField 2) (k + 1) I β (-δ)
  rw [← sub_eq_add_neg] at hJf
  have hgap := frp_sum_box_gap hβ hp hp1 k
  have hsplit := Finset.sum_sdiff hIT (f := fun e =>
    ∫ ω, bond ω e ∂(fvMeasure (plusField 2) (k + 1) T β 0))
  have hrest : -(((T \ I).card : ℝ)) ≤
      ∑ e ∈ T \ I, ∫ ω, bond ω e ∂(fvMeasure (plusField 2) (k + 1) T β 0) := by
    have := Finset.sum_le_sum fun e (_ : e ∈ T \ I) =>
      frp_integral_bond_ge (plusField 2) (k + 1) T β e
    simpa using this
  rw [Finset.sum_sub_distrib] at hgap
  nlinarith [mul_le_mul_of_nonneg_left hgap hδ, mul_le_mul_of_nonneg_left hrest hδ]

lemma frp_card_ratio_ge (k : ℕ) :
    (1 : ℝ) / 9 ≤ ((Ising.boxFinset 2 k).card : ℝ) / ((Ising.boxFinset 2 (k + 1)).card : ℝ) := by
  rw [frp_card_box_succ, psv_volume_card_real, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **Lebowitz in the limit**: `δ (2/(9p)) (g₀ + g₁)` is below the second difference of Onsager's
pressure. -/
lemma frp_lebowitz_limit {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδβ : δ ≤ β)
    (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) :
    δ * (2 / (9 * pOfBeta β) * (frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1))) ≤
      ons_pressure (β + δ) + ons_pressure (β - δ) - 2 * ons_pressure β := by
  set G := frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1) with hG
  have hG0 : 0 ≤ G := add_nonneg (frpGap_nonneg _ _ _) (frpGap_nonneg _ _ _)
  have hR := (frp_plusPressure_sub_tendsto (by linarith : 0 ≤ β + δ) hβ).add
    (frp_freePressure_sub_tendsto (by linarith : 0 ≤ β - δ) hβ)
  have hr := (psv_ratio_card_tendsto_zero 2 (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hL := (hr.const_mul δ).const_sub (δ * (2 / (9 * pOfBeta β) * G))
  rw [mul_zero, sub_zero] at hL
  have hle := le_of_tendsto_of_tendsto' hL hR fun k => by
    have hb := frp_lebowitz_box hβ hδ hp hp1 k
    have hV : (0 : ℝ) < ((Ising.boxFinset 2 (k + 1)).card : ℝ) := by
      rw [frp_card_box_succ]; positivity
    have hq := frp_card_ratio_ge k
    have hpp : 0 ≤ 2 / pOfBeta β := div_nonneg (by norm_num) hp.le
    simp only [Function.comp_apply, frpPlusPressure, frpFreePressure]
    rw [← hG] at hb
    have hdiv := div_le_div_of_nonneg_right hb hV.le
    have key : δ * (2 / (9 * pOfBeta β) * G) ≤
        δ * (2 / pOfBeta β * (((Ising.boxFinset 2 k).card : ℝ) * G)) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ) := by
      rw [mul_div_assoc, show 2 / pOfBeta β * (((Ising.boxFinset 2 k).card : ℝ) * G) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ) = 2 / pOfBeta β * G *
            (((Ising.boxFinset 2 k).card : ℝ) / ((Ising.boxFinset 2 (k + 1)).card : ℝ)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hδ
      rw [show 2 / (9 * pOfBeta β) * G = 2 / pOfBeta β * G * (1 / 9) by field_simp]
      exact mul_le_mul_of_nonneg_left hq (mul_nonneg hpp hG0)
    have e1 : (δ * (2 / pOfBeta β * (((Ising.boxFinset 2 k).card : ℝ) * G) -
        ((bondFinsetTouch 2 (k + 1) \ bondFinsetInternal 2 (k + 1)).card : ℝ))) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ) =
        δ * (2 / pOfBeta β * (((Ising.boxFinset 2 k).card : ℝ) * G)) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ) -
        δ * (((bondFinsetTouch 2 (k + 1) \ bondFinsetInternal 2 (k + 1)).card : ℝ) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ)) := by ring
    have e2 : ((Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) (β + δ) 0) -
          Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) β 0)) +
        (Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) (β - δ) 0) -
          Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0))) /
          ((Ising.boxFinset 2 (k + 1)).card : ℝ) =
        (Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) (β + δ) 0) /
            ((Ising.boxFinset 2 (k + 1)).card : ℝ) -
          Real.log (fvZ (plusField 2) (k + 1) (bondFinsetTouch 2 (k + 1)) β 0) /
            ((Ising.boxFinset 2 (k + 1)).card : ℝ)) +
        (Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) (β - δ) 0) /
            ((Ising.boxFinset 2 (k + 1)).card : ℝ) -
          Real.log (fvZ (minusField 2) (k + 1) (bondFinsetInternal 2 (k + 1)) β 0) /
            ((Ising.boxFinset 2 (k + 1)).card : ℝ)) := by ring
    rw [e1, e2] at hdiv
    linarith
  linarith

/-- Onsager's pressure is differentiable above `β_c`. -/
lemma frp_hasDerivAt_ons_pressure {b : ℝ} (hb : ons_betaC < b) :
    HasDerivAt ons_pressure
      ((1 / (8 * Real.pi ^ 2)) * (onsPhi1 (Real.sinh (2 * b)) * (2 * Real.cosh (2 * b)))) b := by
  have hs : HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (2 * Real.cosh (2 * b)) b := by
    have h1 := (Real.hasDerivAt_sinh (2 * b)).comp b ((hasDerivAt_id b).const_mul 2)
    exact h1.congr_deriv (by ring)
  have hsinh : 1 < Real.sinh (2 * b) := by
    rw [← ons_betaC_sinh]
    exact Real.sinh_strictMono (by linarith)
  have hphi : HasDerivAt onsPhi (onsPhi1 (Real.sinh (2 * b)))
      ((fun x : ℝ => Real.sinh (2 * x)) b) := hasDerivAt_onsPhi hsinh
  have hcomp :=
    HasDerivAt.comp (h₂ := onsPhi) (h := fun x : ℝ => Real.sinh (2 * x)) b hphi hs
  have hfull := (hcomp.const_mul (1 / (8 * Real.pi ^ 2))).const_add (Real.log 2)
  convert hfull using 1
  funext x
  exact ons_pressure_eq_onsPhi x

/-- The symmetric second difference of a function differentiable at `β`, divided by `δ`,
tends to `0` as `δ → 0⁺`. -/
lemma frp_secondDiff_tendsto {f : ℝ → ℝ} {f' β : ℝ} (hf : HasDerivAt f f' β) :
    Tendsto (fun δ => (f (β + δ) + f (β - δ) - 2 * f β) / δ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : HasDerivAt (fun t => f (β + t)) f' 0 := by
    have hf0 : HasDerivAt f f' (β + 0) := by simpa using hf
    simpa using hf0.comp_const_add β 0
  have h2 : HasDerivAt (fun t => f (β - t)) (-f') 0 := by
    have hf0 : HasDerivAt f f' (β - 0) := by simpa using hf
    simpa using hf0.comp_const_sub β 0
  have h := (h1.add h2).tendsto_slope_zero_right
  rw [add_neg_cancel] at h
  refine h.congr fun δ => ?_
  simp only [smul_eq_mul, zero_add, Pi.add_apply, add_zero, sub_zero]
  rw [inv_mul_eq_div]
  congr 1
  ring

/-- **Lebowitz.** Above `β_c` the free and wired `q = 2` random-cluster measures on `ℤ²` give
both nearest-neighbour directions the same probability of being open. -/
theorem frp_gap_eq_zero {β : ℝ} (hβ : ons_betaC < β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) (i : Fin 2) : frpGap hp hp1 (frpBond 0 i) = 0 := by
  have hβ0 : 0 < β := ons_betaC_pos.trans hβ
  set G := frpGap hp hp1 (frpBond 0 0) + frpGap hp hp1 (frpBond 0 1) with hG
  have hG0 : ∀ j, 0 ≤ frpGap hp hp1 (frpBond 0 j) := fun j => frpGap_nonneg _ _ _
  set c := 2 / (9 * pOfBeta β) * G with hc
  have hcpos : 0 ≤ c := mul_nonneg (div_nonneg (by norm_num) (by linarith)) (add_nonneg
    (hG0 0) (hG0 1))
  have hlim := frp_secondDiff_tendsto (frp_hasDerivAt_ons_pressure hβ)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c ≤ (ons_pressure (β + δ) + ons_pressure (β - δ) -
      2 * ons_pressure β) / δ := by
    filter_upwards [Ioo_mem_nhdsGT hβ0] with δ hδ
    rw [le_div_iff₀ hδ.1, mul_comm]
    exact frp_lebowitz_limit hβ0.le hδ.1.le hδ.2.le hp hp1
  have hc0 : c ≤ 0 := ge_of_tendsto hlim hev
  have hc' : c = 0 := le_antisymm hc0 hcpos
  have hpp : 0 < 2 / (9 * pOfBeta β) := div_pos (by norm_num) (by linarith)
  rw [hc] at hc'
  have hG' : G = 0 := (mul_eq_zero.mp hc').resolve_left hpp.ne'
  have e0 : frpGap hp hp1 (frpBond 0 0) = 0 := by linarith [hG0 0, hG0 1]
  have e1 : frpGap hp hp1 (frpBond 0 1) = 0 := by linarith [hG0 0, hG0 1]
  fin_cases i
  · exact e0
  · exact e1

/-- Above `β_c`, the free and wired `q = 2` random-cluster nearest-neighbour edge marginals agree
on `ℤ²`. -/
theorem frp_freeIV_edge_eq_wiredIV {β : ℝ} (hβ : ons_betaC < β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) (x y : Site 2) (hadj : (hypercubicLattice 2).Adj x y) :
    (freeInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site 2)))).real {ω | ω s(x, y) = true} =
      (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site 2)))).real {ω | ω s(x, y) = true} := by
  obtain ⟨z, i, hzi⟩ := frp_exists_bond hadj
  have h := frp_gap_eq_zero hβ hp hp1 i
  rw [← frpGap_bond hp hp1 z i, ← hzi] at h
  unfold frpGap at h
  linarith

/-- **`φ⁰ = φ¹` above `β_c` in two dimensions** (`q = 2`, `p = 1 - e^{-2β}`). -/
theorem frp_freeIV_eq_wiredIV {β : ℝ} (hβ : ons_betaC < β) (hp : 0 < pOfBeta β)
    (hp1 : pOfBeta β < 1) :
    (freeInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site 2)))) =
      (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
        Measure (ConfigSpace (Sym2 (Site 2)))) :=
  frp_freeIV_eq_wiredIV_of_edge hp hp1 (frp_freeIV_edge_eq_wiredIV hβ hp hp1)

/-- **Free and plus nearest-neighbour correlations agree above `β_c`** in two dimensions. -/
theorem frp_nn_free_eq_plus {β : ℝ} (hβ : ons_betaC < β) {x y : Site 2}
    (hadj : (hypercubicLattice 2).Adj x y) :
    ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(freeState 2 β 0 : Measure (ConfigSpace (Site 2))) =
      ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(plusState 2 β 0 : Measure (ConfigSpace (Site 2))) := by
  have hβ0 : 0 < β := ons_betaC_pos.trans hβ
  have hp := pOfBeta_pos hβ0
  have hp1 := pOfBeta_lt_one β
  have h := frp_freeIV_edge_eq_wiredIV hβ hp hp1 x y hadj
  rw [frp_freeIV_edge hβ0.le hp hp1 hadj,
    frp_wiredIV_edge (d := 2) (by norm_num) hβ0.le hp hp1 hadj] at h
  have hpne := hp.ne'
  have : 1 + ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(freeState 2 β 0 : Measure (ConfigSpace (Site 2))) =
      1 + ∫ σ, spinProd ({x, y} : Finset (Site 2)) σ
        ∂(plusState 2 β 0 : Measure (ConfigSpace (Site 2))) := by
    have h2 := congrArg (fun t => t * 2 / pOfBeta β) h
    field_simp at h2
    linarith
  linarith

end Lebowitz

/-! ## H. Row agreement from `φ⁰ = φ¹` and the wired Edwards–Sokal two-point bound -/

section RowAgreement

/-- **Wired Edwards–Sokal two-point bound** (named `Prop`, not proved here): the plus-state row
correlation is at most the wired `q = 2` random-cluster probability that `0` and `(N, 0)` are
connected. This is the infinite-volume Edwards–Sokal identity
`⟨σ₀σ_x⟩⁺ = φ¹(0 ↔ x) + φ¹(0 ↔ ∞, x ↔ ∞, 0 ↮ x)` together with the uniqueness of the infinite
cluster (Burton–Keane), which kills the second term. It involves no Onsager input. -/
def PlusRowWiredConnBound (β : ℝ) : Prop :=
  ∀ (hp : 0 < pOfBeta β) (hp1 : pOfBeta β < 1) (N : ℕ), 1 ≤ N →
    plusRowTwoPoint β N ≤
      infiniteTwoPointReal
        (wiredInfiniteVolume 2 hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site 2)))) (Percolation.origin 2) (rowSite N)

/-- **Free–plus row agreement above `β_c`**, from the wired Edwards–Sokal two-point bound.
The Onsager input (`φ⁰ = φ¹` via Lebowitz and the differentiability of Onsager's pressure) is
proved in this file. -/
theorem freeRowPlusAgreement_of_plusRowWiredConnBound {β : ℝ} (hβ : ons_betaC < β)
    (hES : PlusRowWiredConnBound β) : FreeRowPlusAgreement β := by
  intro N hN
  have hβ0 : 0 < β := ons_betaC_pos.trans hβ
  have hp := pOfBeta_pos hβ0
  have hp1 := pOfBeta_lt_one β
  refine le_antisymm (freeRowTwoPoint_le_plusRowTwoPoint hβ0 hN) ?_
  have h1 := hES hp hp1 N hN
  rw [← frp_freeIV_eq_wiredIV hβ hp hp1] at h1
  have h2 := freeIV_twoPoint_le_freeTwoPoint (d := 2) hβ0 hp hp1 (trl_origin_ne_rowSite hN)
  have h3 : Ising.Infrared.freeTwoPoint 2 β (Percolation.origin 2) (rowSite N) =
      freeRowTwoPoint β N := by
    unfold Ising.Infrared.freeTwoPoint freeRowTwoPoint
    simp only [trl_spinProd_pair _ hN]
  linarith

/-- The McCoy–Wu Toeplitz identity above `β_c`, from the wired Edwards–Sokal two-point bound and
the Pfaffian-to-Toeplitz limit. -/
theorem mcCoyWuToeplitzIdentity_of_plusRowWiredConnBound {β : ℝ} (hβ : ons_betaC < β)
    (h1 : PlusRowWiredConnBound β) (h2 : TorusPfaffianToeplitzLimit β) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_freeRowPlusAgreement (ons_betaC_pos.trans hβ)
    (freeRowPlusAgreement_of_plusRowWiredConnBound hβ h1) h2

/-- Above `β_c`, the lattice magnetization equals Yang's closed form, given the wired
Edwards–Sokal two-point bound and the Pfaffian-to-Toeplitz limit. -/
theorem ising2D_magnetization_eq_yang_of_plusRowWiredConnBound {β : ℝ} (hβ : ons_betaC < β)
    (h1 : PlusRowWiredConnBound β) (h2 : TorusPfaffianToeplitzLimit β) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_freeRowPlusAgreement hβ
    (freeRowPlusAgreement_of_plusRowWiredConnBound hβ h1) h2

end RowAgreement

end StatMech.Onsager
