/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.MixedCurrentSwitching
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.BoxMagnetization
public import PhyslibExt.CondensedMatter.IsingModel.GibbsSimplexInfinite
public import PhyslibExt.CondensedMatter.IsingModel.PlusStateDLRConsistency
public import PhyslibExt.CondensedMatter.IsingModel.Peierls
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.CubicSurfaceTensionZero
public import PhyslibExt.StatisticalMechanics.RandomCluster.EdgeMarginalInfinite
public import PhyslibExt.StatisticalMechanics.RandomCluster.EdgeDensityQ2
public import PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneVolumeLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.IvProperties
public import PhyslibExt.StatisticalMechanics.RandomCluster.Limits

/-!
# Vanishing critical magnetization, unique critical Gibbs state, and 3D critical surface tension

This capstone module completes the pure-v2 formalization of the Aizenman–Duminil-Copin–Sidoravicius
(2015) phase-transition continuity theorem for the nearest-neighbor ferromagnetic Ising model on
`ℤ^d` in every dimension `d ≥ 3`, and closes the unconditional vanishing of the 3D cubic Dobrushin
interface free-energy density at `β_c(3)`.

## i. Overview

1. **Finite-volume 1-edge Edwards–Sokal marginal identities (`q = 2`, `p = 1 - e^{-2β}`):**
   - On any finite graph `G` and `e ∈ G.edgeFinset`, summing the Edwards–Sokal weight over `ω` with
     `ω e = true` multiplies the full spin marginal by `p · monoIndicator σ e = p (1 + σ_e) / 2`.
   - Under free boundary conditions on `boxGraph d n`, this identifies the FK edge-open probability
     with `p (1 + ⟨σ_x σ_y⟩^{free}_{Λ_n}) / 2`.
   - Under wired boundary conditions on `boxGraph d (n + 1)`, this identifies the wired FK edge-open
     probability with `p (1 + ⟨σ_x σ_y⟩^+_{Λ_n}) / 2`.
   - On every non-lattice pair `e ∉ (hypercubicLattice d).edgeSet`, both finite-volume ambient
     measures assign probability `1 / 2` once both endpoints lie in `Λ_n`.
2. **ADCS 2015 (`d ≥ 3`):**
   - Combining the 1-edge Edwards–Sokal marginals with `plusState_nn_twoPoint_eq_freeState_at_betaC`
     shows that `freeInfiniteVolume` and `wiredInfiniteVolume` at `p_c = pOfBeta (betaC d)` have
     identical single-edge marginals on every `e : Sym2 (Site d)`.
   - Since `freeInfiniteVolume ≼ wiredInfiniteVolume` on increasing box events
     (`mvl_infiniteVolume_extremal`), finite-dimensional Strassen coupling forces
     `freeInfiniteVolume = wiredInfiniteVolume`.
   - Combining `freeInfiniteVolume_percolation_eq_zero_at_betaC` with `mfc_magPercoId` +
     `hbx_hisingBox` proves `magnetization d (Ising.betaC d) = 0`.
3. **Unique critical DLR Gibbs state (`d ≥ 3`):**
   - Finite-volume subbox conditioning + Holley monotonicity (`expJ_mono_field`) bounds the `+`
     magnetization at every interior site of `Λ_n` by `fvMagnetization d β r` whenever the shifted
     subbox `x + Λ_r ⊆ Λ_n`.
   - Sending `n → ∞` at `β_c(d)` shows `⟨σ_x⟩^+ = 0 = ⟨σ_x⟩^-` at every site `x : Site d`, so
     `plusState d (betaC d) 0 = minusState d (betaC d) 0`, and `gsi_gibbs_unique_of_phases_eq`
     implies uniqueness of the critical DLR Gibbs state.
4. **Unconditional 3D cubic critical surface tension vanishing (`τ(β_c(3)) = 0`):**
   - An elementary high-temperature `cosh`/`sinh` expansion proves
     `ZJ E J (dobrushinField U h) ≤ ZJ E J h` for all `J ≥ 0`, `h ≥ 0`, giving nonnegativity of
     the Dobrushin interface free-energy density.
   - Combining the subbox interior magnetization bound with
     `cubic_ising_interface_density_le_gap_add_collar` and `fvMagnetization 3 (betaC 3) r → 0`
     yields the unconditional thermodynamic limit
     `Tendsto (cubicInterfaceDensity (Ising.betaC 3)) atTop (𝓝 0)`.

## ii. Key results

- `StatMech.Ising.Criticality.freeInfiniteVolume_eq_wiredInfiniteVolume_at_betaC`
- `StatMech.Ising.Criticality.ising_magnetization_betaC_eq_zero`
- `StatMech.Ising.Criticality.ising_magnetization_betaC_three_eq_zero`
- `StatMech.Ising.Criticality.plusState_eq_minusState_at_betaC`
- `StatMech.Ising.Criticality.ising_gibbs_unique_at_betaC`
- `StatMech.Ising.Criticality.ising_gibbs_unique_at_betaC_three`
- `StatMech.Ising.Criticality.cubic_ising_critical_surface_tension_eq_zero`

## iii. References

- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity of Ising
  model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
- R. G. Edwards and A. D. Sokal, *Generalization of the Fortuin–Kasteleyn–Swendsen–Wang
  representation and Monte Carlo algorithm*, Phys. Rev. D 38 (1988), 2009–2012.
- G. R. Grimmett, *The Random-Cluster Model*, Springer (2006).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset SimpleGraph
open scoped BigOperators ENNReal NNReal StatMech

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.ConfigSpace StatMech.Percolation
open StatMech.FK StatMech.Potts StatMech.Ising StatMech.IsingFK
open StatMech.Sharpness StatMech.Sharpness.InterfaceFreeEnergyUpper
open StatMech.Sharpness.CubicSurfaceTension

/-! ## A. Equality of ordered infinite-volume measures from finite-cylinder domination -/

/-- If `μ` and `ν` are probability measures on `ConfigSpace E` such that `μ ≤ ν` on every
increasing finite-coordinate cylinder event and every single coordinate has the same open
probability under `μ` and `ν`, then `μ = ν`. -/
lemma infiniteMeasure_eq_of_cylinderDom_of_edgeMarg_eq {E : Type*}
    (μ ν : Measure (ConfigSpace E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : ∀ (F : Finset E) (B : Set (ConfigSpace F)), IsUpperSet B →
      μ.real (Finset.restrict F ⁻¹' B) ≤ ν.real (Finset.restrict F ⁻¹' B))
    (hmarg : ∀ e : E, μ.real {ω | ω e = true} = ν.real {ω | ω e = true}) :
    μ = ν := by
  classical
  have hcyl : ∀ (F : Finset E) (A : Set (ConfigSpace F)),
      μ (cylinder F A) = ν (cylinder F A) := by
    intro F A
    let r : ConfigSpace E → ConfigSpace F := Finset.restrict F
    have hr : Measurable r :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : E))
    let μF : ConfigSpace F → ℝ := fun η => μ.real (r ⁻¹' {η})
    let νF : ConfigSpace F → ℝ := fun η => ν.real (r ⁻¹' {η})
    have hμF : 0 ≤ μF := fun _ => measureReal_nonneg
    have hνF : 0 ≤ νF := fun _ => measureReal_nonneg
    have hsumμ : ∑ η, μF η = 1 := fuc_sum_real_preimage_eq_one μ r hr
    have hsumν : ∑ η, νF η = 1 := fuc_sum_real_preimage_eq_one ν r hr
    have hrealμ : ∀ B : Set (ConfigSpace F),
        (measOfMass μF).real B = μ.real (r ⁻¹' B) := by
      intro B
      rw [measOfMass_real_eq_indicator_sum μF hμF]
      exact (fuc_real_preimage_eq_indicator_sum μ r hr B).symm
    have hrealν : ∀ B : Set (ConfigSpace F),
        (measOfMass νF).real B = ν.real (r ⁻¹' B) := by
      intro B
      rw [measOfMass_real_eq_indicator_sum νF hνF]
      exact (fuc_real_preimage_eq_indicator_sum ν r hr B).symm
    have hdomF : measOfMass μF ≼ measOfMass νF := by
      intro B _hB hBinc
      apply (ENNReal.toReal_le_toReal (measure_ne_top (measOfMass μF) B)
        (measure_ne_top (measOfMass νF) B)).mp
      change (measOfMass μF).real B ≤ (measOfMass νF).real B
      rw [hrealμ B, hrealν B]
      exact hdom F B hBinc
    obtain ⟨P, hP⟩ := fuc_isMonotoneCouplingFun_of_dominated
      hμF hνF hsumμ hsumν hdomF
    have hmargF : ∀ e : F, edgeMargProb μF e = edgeMargProb νF e := by
      intro e
      let B : Set (ConfigSpace F) := {η | η e = true}
      have hμedge : edgeMargProb μF e = μ.real (r ⁻¹' B) := by
        calc
          edgeMargProb μF e = eventMassProb μF B := by
            unfold edgeMargProb eventMassProb B
            refine Finset.sum_congr rfl fun η _ => ?_
            by_cases hη : η e = true <;> simp [Set.indicator, hη]
          _ = μ.real (r ⁻¹' B) := (fuc_real_preimage_eq_indicator_sum μ r hr B).symm
      have hνedge : edgeMargProb νF e = ν.real (r ⁻¹' B) := by
        calc
          edgeMargProb νF e = eventMassProb νF B := by
            unfold edgeMargProb eventMassProb B
            refine Finset.sum_congr rfl fun η _ => ?_
            by_cases hη : η e = true <;> simp [Set.indicator, hη]
          _ = ν.real (r ⁻¹' B) := (fuc_real_preimage_eq_indicator_sum ν r hr B).symm
      rw [hμedge, hνedge]
      have hpre : r ⁻¹' B = {ω : ConfigSpace E | ω e.1 = true} := by ext ω; rfl
      rw [hpre, hmarg e.1]
    have hmass : μF = νF := mass_eq_of_monotoneCoupling_of_edgeMarg_eq hP hmargF
    have hreal : μ.real (cylinder F A) = ν.real (cylinder F A) := by
      change μ.real (r ⁻¹' A) = ν.real (r ⁻¹' A)
      rw [← hrealμ A, ← hrealν A, hmass]
    unfold Measure.real at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hreal
  apply ext_of_generate_finite (measurableCylinders (fun _ : E => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨F, A, _hA, rfl⟩ := (mem_measurableCylinders C).mp hC
    exact hcyl F A
  · rw [measure_univ, measure_univ]

/-! ## B. Finite-volume 1-edge Edwards–Sokal marginal identities -/

section FiniteEdgeMarginals

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pointwise Edwards–Sokal 1-edge open identity: for any graph edge `e₀ ∈ G.edgeFinset` and
any coloring `σ`, restricting the bond sum to `ω e₀ = true` multiplies the full bond sum by
`p · monoIndicator σ e₀`. -/
lemma esWeight_sum_omega_open {q : ℕ} (p : ℝ) (σ : V → Fin q) {e₀ : Sym2 V}
    (he₀ : e₀ ∈ G.edgeFinset) :
    (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then esWeight G p σ ω else 0) =
      p * Potts.monoIndicator σ e₀ * ∑ ω : ConfigSpace (Sym2 V), esWeight G p σ ω := by
  let f : Sym2 V → Bool → ℝ := fun e b =>
    if e = e₀ then (if b then esCoeff G p σ e true else 0) else esCoeff G p σ e b
  have hlhs : (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then esWeight G p σ ω else 0) =
      ∑ ω : ConfigSpace (Sym2 V), ∏ e : Sym2 V, f e (ω e) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω e₀ = true
    · rw [ite_eq_left hω, esWeight_eq_prod_univ]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [f]
      by_cases he : e = e₀
      · subst he; rw [ite_eq_left rfl, ite_eq_left hω, hω]
      · rw [ite_eq_right he]
    · rw [ite_eq_right hω]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      dsimp only [f]
      rw [ite_eq_left rfl, ite_eq_right hω]
  rw [hlhs, ← Fintype.prod_sum, esWeight_sum_omega,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
  have hrest :
      (∏ e ∈ Finset.univ.erase e₀, ∑ b : Bool, f e b) =
        ∏ e ∈ Finset.univ.erase e₀, ∑ b : Bool, esCoeff G p σ e b := by
    refine Finset.prod_congr rfl fun e he => ?_
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [ite_eq_right hne]
  rw [hrest, ← mul_assoc]
  congr 1
  have hL0 : ∑ b : Bool, f e₀ b = p * Potts.monoIndicator σ e₀ := by
    rw [Fintype.sum_bool]
    dsimp only [f]
    simp [esCoeff, he₀]
  rw [hL0, esCoeff_bool_sum, ite_eq_left he₀]
  induction e₀ using Sym2.inductionOn with
  | _ x y =>
    rw [Potts.monoIndicator_mk]
    by_cases hxy : σ x = σ y
    · rw [ite_eq_left hxy]; ring
    · rw [ite_eq_right hxy]; ring

/-- On any non-edge `e₀ ∉ G.edgeFinset`, the ambient free FK probability that `ω e₀ = true` is
`1 / 2`. -/
lemma fkProb_nonEdge_open_eq_half {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {e₀ : Sym2 V} (he₀ : e₀ ∉ G.edgeFinset) :
    (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then fkProb G p q ω else 0) = 1 / 2 := by
  let flipE : ConfigSpace (Sym2 V) ≃ ConfigSpace (Sym2 V) :=
    { toFun := fun ω => Function.update ω e₀ (!ω e₀)
      invFun := fun ω => Function.update ω e₀ (!ω e₀)
      left_inv := fun ω => by
        funext e; by_cases he : e = e₀ <;> simp [he]
      right_inv := fun ω => by
        funext e; by_cases he : e = e₀ <;> simp [he] }
  have hpres : ∀ ω : ConfigSpace (Sym2 V), fkProb G p q (flipE ω) = fkProb G p q ω := by
    intro ω
    unfold fkProb fkWeight
    have hedge : edgeProduct G p (flipE ω) = edgeProduct G p ω := by
      unfold edgeProduct
      refine Finset.prod_congr rfl fun e he => ?_
      have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
      simp [flipE, hne]
    have hsub : FK.openSub G (flipE ω) = FK.openSub G ω := by
      ext x y
      simp only [FK.openSub_adj]
      constructor
      · rintro ⟨hadj, hopen⟩
        have hne : s(x, y) ≠ e₀ := fun h => he₀ (h ▸ SimpleGraph.mem_edgeFinset.mpr hadj)
        simp only [flipE, Equiv.coe_fn_mk, Function.update_of_ne hne] at hopen
        exact ⟨hadj, hopen⟩
      · rintro ⟨hadj, hopen⟩
        have hne : s(x, y) ≠ e₀ := fun h => he₀ (h ▸ SimpleGraph.mem_edgeFinset.mpr hadj)
        simp only [flipE, Equiv.coe_fn_mk, Function.update_of_ne hne]
        exact ⟨hadj, hopen⟩
    have hcl : FK.numClusters G (flipE ω) = FK.numClusters G ω := by
      unfold FK.numClusters; simp only [hsub]
    rw [hedge, hcl]
  have hsymm :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then fkProb G p q ω else 0) =
        ∑ ω : ConfigSpace (Sym2 V), if !ω e₀ then fkProb G p q ω else 0 := by
    rw [← flipE.sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hpres ω]
    simp only [flipE, Equiv.coe_fn_mk, Function.update_self]
  have hsum :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then fkProb G p q ω else 0) +
        (∑ ω : ConfigSpace (Sym2 V), if !ω e₀ then fkProb G p q ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ω : ConfigSpace (Sym2 V),
          ((if ω e₀ then fkProb G p q ω else 0) + (if !ω e₀ then fkProb G p q ω else 0)) =
        ∑ ω : ConfigSpace (Sym2 V), fkProb G p q ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e₀ <;> simp
      _ = 1 := fkProb_sum_eq_one G hp hp1 hq
  linarith

/-- On any non-edge `e₀ ∉ G.edgeFinset`, the ambient wired FK probability that `ω e₀ = true` is
`1 / 2`. -/
lemma wiredFkProb_nonEdge_open_eq_half (bdry : V → Prop)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {e₀ : Sym2 V} (he₀ : e₀ ∉ G.edgeFinset) :
    (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then wiredFkProb G bdry p q ω else 0) = 1 / 2 := by
  classical
  let flipE : ConfigSpace (Sym2 V) ≃ ConfigSpace (Sym2 V) :=
    { toFun := fun ω => Function.update ω e₀ (!ω e₀)
      invFun := fun ω => Function.update ω e₀ (!ω e₀)
      left_inv := fun ω => by
        funext e; by_cases he : e = e₀ <;> simp [he]
      right_inv := fun ω => by
        funext e; by_cases he : e = e₀ <;> simp [he] }
  have hpres : ∀ ω : ConfigSpace (Sym2 V),
      wiredFkProb G bdry p q (flipE ω) = wiredFkProb G bdry p q ω := by
    intro ω
    unfold wiredFkProb wiredFkWeight
    have hedge : edgeProduct G p (flipE ω) = edgeProduct G p ω := by
      unfold edgeProduct
      refine Finset.prod_congr rfl fun e he => ?_
      have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
      simp [flipE, hne]
    have hwg : wiredGraph G bdry (flipE ω) = wiredGraph G bdry ω := by
      ext x y
      simp only [wiredGraph_adj]
      constructor
      · rintro (⟨hadj, hopen⟩ | hbd)
        · have hne : s(x, y) ≠ e₀ := fun h => he₀ (h ▸ SimpleGraph.mem_edgeFinset.mpr hadj)
          simp only [flipE, Equiv.coe_fn_mk, Function.update_of_ne hne] at hopen
          exact Or.inl ⟨hadj, hopen⟩
        · exact Or.inr hbd
      · rintro (⟨hadj, hopen⟩ | hbd)
        · have hne : s(x, y) ≠ e₀ := fun h => he₀ (h ▸ SimpleGraph.mem_edgeFinset.mpr hadj)
          simp only [flipE, Equiv.coe_fn_mk, Function.update_of_ne hne]
          exact Or.inl ⟨hadj, hopen⟩
        · exact Or.inr hbd
    have hcl : numClustersWired G bdry (flipE ω) = numClustersWired G bdry ω := by
      unfold numClustersWired; rw [hwg]
    rw [hedge, hcl]
  have hsymm :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then wiredFkProb G bdry p q ω else 0) =
        ∑ ω : ConfigSpace (Sym2 V), if !ω e₀ then wiredFkProb G bdry p q ω else 0 := by
    rw [← flipE.sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hpres ω]
    simp only [flipE, Equiv.coe_fn_mk, Function.update_self]
  have hsum :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then wiredFkProb G bdry p q ω else 0) +
        (∑ ω : ConfigSpace (Sym2 V), if !ω e₀ then wiredFkProb G bdry p q ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ω : ConfigSpace (Sym2 V),
          ((if ω e₀ then wiredFkProb G bdry p q ω else 0) +
            (if !ω e₀ then wiredFkProb G bdry p q ω else 0)) =
        ∑ ω : ConfigSpace (Sym2 V), wiredFkProb G bdry p q ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          cases ω e₀ <;> simp
      _ = 1 := wiredFkProb_sum_eq_one G bdry hp hp1 hq
  linarith

/-- Free 1-edge Edwards–Sokal marginal identity (`q = 2`, `p = pOfBeta β`) on any finite graph `G`.
-/
lemma fkProb_edge_open_eq_potts {β : ℝ} {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then fkProb G (pOfBeta β) 2 ω else 0) =
      pOfBeta β *
        (1 + ∑ σ : V → Fin 2, Potts.pottsProb G 2 (2 * β) 1 σ * isingBond σ e₀) / 2 := by
  have hp : pOfBeta β = 1 - Real.exp (-((2 * β) * 1)) := by unfold pOfBeta; ring_nf
  have hLHS :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then fkProb G (pOfBeta β) 2 ω else 0) =
        (∑ σ : V → Fin 2, ∑ ω : ConfigSpace (Sym2 V),
            if ω e₀ then esWeight G (pOfBeta β) σ ω else 0) / esZ G 2 (pOfBeta β) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω e₀ = true
    · rw [ite_eq_left hω, Finset.sum_congr rfl (fun σ _ => ite_eq_left hω)]
      exact (esSecondMarginal_eq_fkProb G 2 (pOfBeta β) ω).symm
    · rw [ite_eq_right hω, Finset.sum_congr rfl (fun σ _ => ite_eq_right hω),
        Finset.sum_const_zero, zero_div]
  rw [hLHS]
  have hRHS :
      (∑ σ : V → Fin 2, ∑ ω : ConfigSpace (Sym2 V),
          if ω e₀ then esWeight G (pOfBeta β) σ ω else 0) / esZ G 2 (pOfBeta β) =
        pOfBeta β * ∑ σ : V → Fin 2,
          Potts.pottsProb G 2 (2 * β) 1 σ * Potts.monoIndicator σ e₀ := by
    simp_rw [esWeight_sum_omega_open G (pOfBeta β) _ he₀, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_div_assoc]
    have hmarg : (∑ ω : ConfigSpace (Sym2 V), esWeight G (pOfBeta β) σ ω) /
        esZ G 2 (pOfBeta β) = Potts.pottsProb G 2 (2 * β) 1 σ := by
      rw [hp]; exact esFirstMarginal_eq_pottsProb G 2 (2 * β) 1 σ
    rw [hmarg, mul_comm]
  rw [hRHS]
  have hmono :
      (∑ σ : V → Fin 2, Potts.pottsProb G 2 (2 * β) 1 σ * Potts.monoIndicator σ e₀) =
        (1 + ∑ σ : V → Fin 2, Potts.pottsProb G 2 (2 * β) 1 σ * isingBond σ e₀) / 2 := by
    have hpt : ∀ σ : V → Fin 2,
        Potts.pottsProb G 2 (2 * β) 1 σ * Potts.monoIndicator σ e₀ =
          (Potts.pottsProb G 2 (2 * β) 1 σ +
            Potts.pottsProb G 2 (2 * β) 1 σ * isingBond σ e₀) / 2 := fun σ => by
      rw [monoIndicator_eq_isingBond]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib,
      Potts.pottsProb_sum_eq_one G 2 (2 * β) 1]
  rw [hmono, mul_div_assoc]

/-- Wired 1-edge Edwards–Sokal marginal identity (`q = 2`, `p = pOfBeta β`) on any finite graph `G`
with nonempty boundary `bdry`. -/
lemma wiredFkProb_edge_open_eq_pottsWired (bdry : V → Prop) [DecidablePred bdry]
    {v₀ : V} (hv₀ : bdry v₀) {β : ℝ} {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then wiredFkProb G bdry (pOfBeta β) 2 ω else 0) =
      pOfBeta β *
        (1 + ∑ σ : V → Fin 2,
          pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * isingBond σ e₀) / 2 := by
  have hp : pOfBeta β = 1 - Real.exp (-((2 * β) * 1)) := by unfold pOfBeta; ring_nf
  have hcl : ∀ ω : ConfigSpace (Sym2 V), 1 ≤ numClustersBC G (boundaryCliqueGraph bdry) ω :=
    fun ω => by
      classical
      rw [numClustersBC, Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨(wiredSub G bdry ω).connectedComponentMk v₀⟩
  have hLHS :
      (∑ ω : ConfigSpace (Sym2 V), if ω e₀ then wiredFkProb G bdry (pOfBeta β) 2 ω else 0) =
        (∑ σ : V → Fin 2, ∑ ω : ConfigSpace (Sym2 V),
            if ω e₀ then esWeightWired G bdry (0 : Fin 2) (pOfBeta β) σ ω else 0) /
          esZWired G bdry 2 (0 : Fin 2) (pOfBeta β) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω e₀ = true
    · rw [ite_eq_left hω, Finset.sum_congr rfl (fun σ _ => ite_eq_left hω)]
      have hsec := esWiredSecondMarginal_eq_bcProb G bdry (0 : Fin 2) (pOfBeta β) ω v₀ hv₀
        (by norm_num : 0 < 2) hcl
      rw [bcProb_clique_eq_wiredFkProb] at hsec
      exact hsec.symm
    · rw [ite_eq_right hω, Finset.sum_congr rfl (fun σ _ => ite_eq_right hω),
        Finset.sum_const_zero, zero_div]
  rw [hLHS]
  have hwire_open : ∀ σ : V → Fin 2,
      (∑ ω : ConfigSpace (Sym2 V),
          if ω e₀ then esWeightWired G bdry (0 : Fin 2) (pOfBeta β) σ ω else 0) =
        pOfBeta β * Potts.monoIndicator σ e₀ *
          ∑ ω : ConfigSpace (Sym2 V), esWeightWired G bdry (0 : Fin 2) (pOfBeta β) σ ω := by
    intro σ
    unfold esWeightWired
    by_cases hbf : BoundaryFixed bdry (0 : Fin 2) σ
    · simp only [ite_eq_left hbf]
      exact esWeight_sum_omega_open G (pOfBeta β) σ he₀
    · simp [ite_eq_right hbf]
  have hRHS :
      (∑ σ : V → Fin 2, ∑ ω : ConfigSpace (Sym2 V),
          if ω e₀ then esWeightWired G bdry (0 : Fin 2) (pOfBeta β) σ ω else 0) /
        esZWired G bdry 2 (0 : Fin 2) (pOfBeta β) =
        pOfBeta β * ∑ σ : V → Fin 2,
          pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * Potts.monoIndicator σ e₀ := by
    simp_rw [hwire_open, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_div_assoc]
    have hmarg : (∑ ω : ConfigSpace (Sym2 V),
          esWeightWired G bdry (0 : Fin 2) (pOfBeta β) σ ω) /
        esZWired G bdry 2 (0 : Fin 2) (pOfBeta β) =
        pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ := by
      rw [hp]; exact esWiredFirstMarginal_eq_pottsProbWired G bdry (0 : Fin 2) (2 * β) 1 σ
    rw [hmarg, mul_comm]
  rw [hRHS]
  have hmono :
      (∑ σ : V → Fin 2,
          pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * Potts.monoIndicator σ e₀) =
        (1 + ∑ σ : V → Fin 2,
          pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * isingBond σ e₀) / 2 := by
    have hpt : ∀ σ : V → Fin 2,
        pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * Potts.monoIndicator σ e₀ =
          (pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ +
            pottsProbWired G bdry 2 (0 : Fin 2) (2 * β) 1 σ * isingBond σ e₀) / 2 := fun σ => by
      rw [monoIndicator_eq_isingBond]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib,
      pottsProbWired_sum_eq_one G bdry 2 (0 : Fin 2) (2 * β) 1]
  rw [hmono, mul_div_assoc]

end FiniteEdgeMarginals

/-! ## C. Box-level FK edge marginals and ADCS 2015 (`d ≥ 3`) -/

section LatticeEdgeMarginalsAndADCS

variable {d : ℕ}

private lemma extendEdge_preimage_open (d n : ℕ) (eb : Sym2 (boxVerts d n)) :
    extendEdge d n ⁻¹' {ω : ConfigSpace (Sym2 (Site d)) | ω (edgeIncl d n eb) = true} =
      {τ : ConfigSpace (Sym2 (boxVerts d n)) | τ eb = true} := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, extendEdge]
  have hmem : edgeIncl d n eb ∈ Set.range (edgeIncl d n) := ⟨eb, rfl⟩
  rw [dite_eq_left hmem]
  have hch : hmem.choose = eb := edgeIncl_injective d n hmem.choose_spec
  rw [hch]

lemma freeFiniteMeasure_edgeOpen_eq_sum (d n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (eb : Sym2 (boxVerts d n)) :
    (freeFiniteMeasure d n hp hp1 hq : Measure (ConfigSpace (Sym2 (Site d)))).real
        {ω | ω (edgeIncl d n eb) = true} =
      ∑ τ : ConfigSpace (Sym2 (boxVerts d n)),
        if τ eb then fkProb (boxGraph d n) p q τ else 0 := by
  have hmeas : MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | ω (edgeIncl d n eb) = true} := by
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω (edgeIncl d n eb)) ⁻¹' {true})
    exact (measurable_pi_apply _) MeasurableSet.of_discrete
  unfold freeFiniteMeasure Measure.real
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply (measurable_extendEdge d n) hmeas, extendEdge_preimage_open,
    fkPMF_toMeasure_toReal]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : τ eb = true
  · rw [Set.indicator_of_mem h, one_mul, ite_eq_left h]
  · rw [Set.indicator_of_notMem h, zero_mul, ite_eq_right h]

lemma wiredFiniteMeasure_edgeOpen_eq_sum (d n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (eb : Sym2 (boxVerts d n)) :
    (wiredFiniteMeasure d n hp hp1 hq : Measure (ConfigSpace (Sym2 (Site d)))).real
        {ω | ω (edgeIncl d n eb) = true} =
      ∑ τ : ConfigSpace (Sym2 (boxVerts d n)),
        if τ eb then wiredFkProb (boxGraph d n) (boxBoundary d n) p q τ else 0 := by
  have hmeas : MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | ω (edgeIncl d n eb) = true} := by
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω (edgeIncl d n eb)) ⁻¹' {true})
    exact (measurable_pi_apply _) MeasurableSet.of_discrete
  unfold wiredFiniteMeasure Measure.real
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_apply (measurable_extendEdge d n) hmeas, extendEdge_preimage_open,
    wiredFkPMF_toMeasure_toReal]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : τ eb = true
  · rw [Set.indicator_of_mem h, one_mul, ite_eq_left h]
  · rw [Set.indicator_of_notMem h, zero_mul, ite_eq_right h]

private lemma pottsProb_boxGraph_isingBond_eq_freeMeasure (d n : ℕ) (β : ℝ)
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
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_boxFinset,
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

private lemma pottsProbWired_boxGraph_isingBond_eq_plusMeasure (d n : ℕ) (β : ℝ)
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

/-- **ADCS 2015 FK uniqueness at `β_c(d)` (`d ≥ 3`):** at `p_c = 1 - e^{-2 β_c(d)}`, the free and
wired infinite-volume `q = 2` FK measures on `ℤ^d` coincide. -/
theorem freeInfiniteVolume_eq_wiredInfiniteVolume_at_betaC (hd : 2 < d) :
    (freeInfiniteVolume d
        (pOfBeta_betaC_pos (by omega : 2 ≤ d))
        (pOfBeta_lt_one (Ising.betaC d))
        (by norm_num : (0 : ℝ) < 2) : Measure (ConfigSpace (Sym2 (Site d)))) =
      (wiredInfiniteVolume d
        (pOfBeta_betaC_pos (by omega : 2 ≤ d))
        (pOfBeta_lt_one (Ising.betaC d))
        (by norm_num : (0 : ℝ) < 2) : Measure (ConfigSpace (Sym2 (Site d)))) := by
  classical
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  set β := Ising.betaC d
  have hp := pOfBeta_betaC_pos (by omega : 2 ≤ d)
  have hp1 := pOfBeta_lt_one β
  set p := pOfBeta β
  -- Step 1: finite-cylinder domination `freeInfiniteVolume ≤ wiredInfiniteVolume`
  have hdom : ∀ (F : Finset (Sym2 (Site d))) (B : Set (ConfigSpace F)), IsUpperSet B →
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        ((Finset.restrict F : ConfigSpace (Sym2 (Site d)) → ConfigSpace F) ⁻¹' B) ≤
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
        ((Finset.restrict F : ConfigSpace (Sym2 (Site d)) → ConfigSpace F) ⁻¹' B) := by
    intro F B hBinc
    -- Enclose all endpoints of edges in `F` inside `box d N`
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
      have heq : (fun e : ↥F => ω (edgeIncl d N (hF_in e.1 e.2).choose)) = Finset.restrict F ω := by
        funext e
        rw [(hF_in e.1 e.2).choose_spec]
        rfl
      rw [heq]
    rw [hpre]
    exact (mvl_infiniteVolume_extremal N hp hp1 hSinc).2.2
  -- Step 2: equal single-edge marginals on every `e : Sym2 (Site d)`
  have hmarg : ∀ e : Sym2 (Site d),
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} =
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2) :
          Measure (ConfigSpace (Sym2 (Site d)))).real {ω | ω e = true} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨N, hN⟩ := finite_subset_box ({x, y} : Set (Site d)) (Set.toFinite _)
      have hxN : x ∈ box d N := hN (by simp)
      have hyN : y ∈ box d N := hN (by simp)
      let ebN : Sym2 (boxVerts d N) := s(⟨x, hxN⟩, ⟨y, hyN⟩)
      have hev : {ω : ConfigSpace (Sym2 (Site d)) | ω s(x, y) = true} =
          boxRestrict d N ⁻¹' boxEdgeOpenEvent d N ebN := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, boxRestrict, boxEdgeOpenEvent,
          ebN, edgeIncl, Sym2.map_mk]
      rw [hev]
      have hfree_lim := fk_free_infinite_measure N hp hp1 (boxEdgeOpenEvent_isIncreasing d N ebN)
      have hwired_lim := fk_wired_infinite_measure N hp hp1 (boxEdgeOpenEvent_isIncreasing d N ebN)
      by_cases hadj : (hypercubicLattice d).Adj x y
      · have hne : x ≠ y := hadj.ne
        have hfree_val : Tendsto (fun m =>
            (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
              (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N ebN))
            atTop (𝓝 (p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
              ∂(freeState d β 0 : Measure _)) / 2)) := by
          have hlim_rhs : Tendsto (fun m =>
              p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
                ∂(freeMeasure d m β 0 : Measure _)) / 2)
              atTop (𝓝 (p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
                ∂(freeState d β 0 : Measure _)) / 2)) :=
            (((tendsto_const_nhds (x := (1 : ℝ))).add
              (freeMeasure_spinProd_tendsto hβ.le {x, y})).const_mul p).div_const 2
          refine hlim_rhs.congr' ?_
          filter_upwards [eventually_ge_atTop N] with m hm
          have hxm : x ∈ box d m := box_mono d hm hxN
          have hym : y ∈ box d m := box_mono d hm hyN
          let ebm : Sym2 (boxVerts d m) := s(⟨x, hxm⟩, ⟨y, hym⟩)
          have hmem : ebm ∈ (boxGraph d m).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj
          rw [← hev]
          have hincl : edgeIncl d m ebm = s(x, y) := rfl
          rw [← hincl, freeFiniteMeasure_edgeOpen_eq_sum, fkProb_edge_open_eq_potts _ hmem,
            pottsProb_boxGraph_isingBond_eq_freeMeasure d m β hxm hym hne]
        have hwired_val : Tendsto (fun m =>
            (wiredFiniteMeasure d (m + 1) hp hp1 (by norm_num : (0 : ℝ) < 2) : Measure _).real
              (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N ebN))
            atTop (𝓝 (p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
              ∂(plusState d β 0 : Measure _)) / 2)) := by
          have hlim_rhs : Tendsto (fun m =>
              p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
                ∂(plusMeasure d m β 0 : Measure _)) / 2)
              atTop (𝓝 (p * (1 + ∫ σ, spinProd ({x, y} : Finset (Site d)) σ
                ∂(plusState d β 0 : Measure _)) / 2)) :=
            (((tendsto_const_nhds (x := (1 : ℝ))).add
              (plusMeasure_spinProd_tendsto hβ.le {x, y})).const_mul p).div_const 2
          refine hlim_rhs.congr' ?_
          filter_upwards [eventually_ge_atTop N] with m hm
          have hxm : x ∈ box d m := box_mono d hm hxN
          have hym : y ∈ box d m := box_mono d hm hyN
          let ebm : Sym2 (boxVerts d (m + 1)) :=
            s(⟨x, box_subset_succ d m hxm⟩, ⟨y, box_subset_succ d m hym⟩)
          have hmem : ebm ∈ (boxGraph d (m + 1)).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj
          obtain ⟨v₀, hv₀⟩ := boxBoundary_nonempty d (m + 1) (by omega) (by omega)
          rw [← hev]
          have hincl : edgeIncl d (m + 1) ebm = s(x, y) := rfl
          rw [← hincl, wiredFiniteMeasure_edgeOpen_eq_sum,
            wiredFkProb_edge_open_eq_pottsWired _ _ hv₀ hmem,
            pottsProbWired_boxGraph_isingBond_eq_plusMeasure d m β hxm hym hne]
        have hF := tendsto_nhds_unique hfree_lim hfree_val
        have hW := tendsto_nhds_unique (hwired_lim.comp (tendsto_add_atTop_nat 1)) hwired_val
        rw [hF, hW, plusState_nn_twoPoint_eq_freeState_at_betaC hd hadj]
      · -- Non-lattice edge: both finite-volume measures assign probability `1 / 2` for `m ≥ N`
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

/-- **Aizenman–Duminil-Copin–Sidoravicius (2015) Theorem (`d ≥ 3`):**
the spontaneous magnetization of the nearest-neighbor ferromagnetic Ising model on `ℤ^d` vanishes
at the critical inverse temperature `β_c(d)`. -/
theorem ising_magnetization_betaC_eq_zero (hd : 2 < d) :
    magnetization d (Ising.betaC d) = 0 := by
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  have hp := pOfBeta_betaC_pos (by omega : 2 ≤ d)
  have hp1 := pOfBeta_lt_one (Ising.betaC d)
  rw [Ising.mfc_magPercoId d (by omega) (IsingFK.hbx_hisingBox d) (Ising.betaC d) hβ hp hp1]
  unfold FK.fkTheta
  rw [← freeInfiniteVolume_eq_wiredInfiniteVolume_at_betaC hd]
  exact freeInfiniteVolume_percolation_eq_zero_at_betaC hd

/-- **3D Ising Critical Continuity Theorem:** `m*(β_c(3)) = 0`. -/
theorem ising_magnetization_betaC_three_eq_zero :
    magnetization 3 (Ising.betaC 3) = 0 :=
  ising_magnetization_betaC_eq_zero (by norm_num)

end LatticeEdgeMarginalsAndADCS

/-! ## D. Subbox conditioning, unique critical Gibbs state, and 3D critical surface tension -/

section SubboxAndSurfaceTension

variable {d : ℕ}

/-- Finite-volume subbox conditioning + Holley domination: for any finite graph `(V, E)` with
non-diagonal edges `E`, ferromagnetic coupling `β ≥ 0`, field `h : V → ℝ`, subset `U : Finset V`,
and site `u ∈ U`, clamping all spins outside `U` to `+1` increases the magnetization at `u`. -/
lemma expJ_subbox_spin_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β)
    (h : V → ℝ) (U : Finset V) {u : V} (hu : u ∈ U) :
    let E_U : Finset (Sym2 ↥U) :=
      ((Finset.univ : Finset (Sym2 ↥U)).filter fun e => Sym2.map Subtype.val e ∈ E)
    let h_U : ↥U → ℝ := fun x =>
      h x.1 + β * ((E.filter fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U).card : ℝ)
    expJ E (fun _ => β) h (fun s => spin s u) ≤
      expJ E_U (fun _ => β) h_U (fun s => spin s ⟨u, hu⟩) := by
  classical
  intro E_U h_U
  -- Partition `ConfigSpace V` into inside (`↥U`) and outside (`{v : V // v ∉ U}`)
  let eSplit : ConfigSpace V ≃ ConfigSpace ↥U × ConfigSpace {v : V // v ∉ U} :=
    Equiv.piEquivPiSubtypeProd (fun v : V => v ∈ U) (fun _ => Bool)
  -- Partition `E` into `E_in`, `E_bdry`, `E_out`
  let E_in : Finset (Sym2 V) := E.filter fun e => ∀ w ∈ e, w ∈ U
  let E_bdry : Finset (Sym2 V) := E.filter fun e => (∃ w ∈ e, w ∈ U) ∧ (∃ w ∈ e, w ∉ U)
  let E_out : Finset (Sym2 V) := E.filter fun e => ∀ w ∈ e, w ∉ U
  have hE_split : ∀ f : Sym2 V → ℝ,
      ∑ e ∈ E, f e = (∑ e ∈ E_in, f e) + (∑ e ∈ E_bdry, f e) + (∑ e ∈ E_out, f e) := by
    intro f
    have h1 : E_in ∪ E_bdry = E.filter fun e => ∃ w ∈ e, w ∈ U := by
      ext e
      simp only [E_in, E_bdry, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, hall⟩ | ⟨he, hex, _⟩)
        · induction e using Sym2.inductionOn with
          | _ a b => exact ⟨he, a, Sym2.mem_mk_left _ _, hall a (Sym2.mem_mk_left _ _)⟩
        · exact ⟨he, hex⟩
      · rintro ⟨he, hex⟩
        by_cases hall : ∀ w ∈ e, w ∈ U
        · exact Or.inl ⟨he, hall⟩
        · push Not at hall; exact Or.inr ⟨he, hex, hall⟩
    have hdisj1 : Disjoint E_in E_bdry := by
      rw [Finset.disjoint_left]
      intro e h1' h2'
      obtain ⟨w, hw, hwout⟩ := (Finset.mem_filter.mp h2').2.2
      exact hwout ((Finset.mem_filter.mp h1').2 w hw)
    have hdisj2 : Disjoint (E.filter fun e => ∃ w ∈ e, w ∈ U) E_out := by
      rw [Finset.disjoint_left]
      intro e h1' h2'
      obtain ⟨w, hw, hwin⟩ := (Finset.mem_filter.mp h1').2
      exact (Finset.mem_filter.mp h2').2 w hw hwin
    have hunion2 : (E.filter fun e => ∃ w ∈ e, w ∈ U) ∪ E_out = E := by
      ext e
      simp only [E_out, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        by_cases hex : ∃ w ∈ e, w ∈ U
        · exact Or.inl ⟨he, hex⟩
        · push Not at hex; exact Or.inr ⟨he, hex⟩
    rw [← Finset.sum_union hdisj1, h1, ← Finset.sum_union hdisj2, hunion2]
  -- Bijection between `E_U` and `E_in` via `Sym2.map Subtype.val`
  have himg_in : E_U.image (Sym2.map Subtype.val) = E_in := by
    ext e
    simp only [E_U, E_in, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨eb, heb, rfl⟩
      refine ⟨heb, ?_⟩
      intro w hw
      obtain ⟨z, _, rfl⟩ := Sym2.mem_map.mp hw
      exact z.2
    · rintro ⟨he, hall⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        have ha : a ∈ U := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∈ U := hall b (Sym2.mem_mk_right _ _)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
  -- For each boundary edge `e ∈ E_bdry`, extract its unique inner and outer endpoints
  have hbdry_pair : ∀ e ∈ E_bdry,
      ∃ (x : ↥U) (y : {v : V // v ∉ U}), e = s(x.1, y.1) := by
    intro e he
    obtain ⟨_, ⟨w₁, hw₁, hw₁U⟩, ⟨w₂, hw₂, hw₂U⟩⟩ := Finset.mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hw₁ with h1 | h1 <;>
        rcases Sym2.mem_iff.mp hw₂ with h2 | h2
      · exact absurd (h1 ▸ hw₁U) (h2 ▸ hw₂U)
      · exact ⟨⟨a, h1 ▸ hw₁U⟩, ⟨b, h2 ▸ hw₂U⟩, rfl⟩
      · exact ⟨⟨b, h1 ▸ hw₁U⟩, ⟨a, h2 ▸ hw₂U⟩, Sym2.eq_swap⟩
      · exact absurd (h1 ▸ hw₁U) (h2 ▸ hw₂U)
  -- For any outer configuration `t`, define the effective field `hEff' t` on `↥U`
  let outerSpin : ConfigSpace {v : V // v ∉ U} → Sym2 V → ℝ := fun t e =>
    if he : e ∈ E_bdry then
      spin (eSplit.symm (fun _ => true, t)) (hbdry_pair e he).choose_spec.choose.1
    else 0
  let hEff' : ConfigSpace {v : V // v ∉ U} → ↥U → ℝ := fun t x =>
    h x.1 + β * ∑ e ∈ E_bdry.filter (fun e => x.1 ∈ e), outerSpin t e
  have hEff_le : ∀ (t : ConfigSpace {v : V // v ∉ U}) (x : ↥U), hEff' t x ≤ h_U x := by
    intro t x
    dsimp only [hEff', h_U]
    have hfilt : E_bdry.filter (fun e => x.1 ∈ e) =
        E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U) := by
      ext e
      simp only [E_bdry, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _, hexout⟩, hx⟩; exact ⟨he, hx, hexout⟩
      · rintro ⟨he, hx, hexout⟩; exact ⟨⟨he, ⟨x.1, hx, x.2⟩, hexout⟩, hx⟩
    rw [hfilt]
    have hsum_le :
        (∑ e ∈ E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U), outerSpin t e) ≤
          ((E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U)).card : ℝ) := by
      calc
        (∑ e ∈ E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U), outerSpin t e)
            ≤ ∑ _e ∈ E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U), (1 : ℝ) := by
              refine Finset.sum_le_sum fun e _ => ?_
              dsimp only [outerSpin]
              split
              · exact (abs_le.mp (abs_spin_le_one _ _)).2
              · norm_num
        _ = ((E.filter (fun e => x.1 ∈ e ∧ ∃ w ∈ e, w ∉ U)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_left hsum_le hβ]
  -- Factor `wJ E (fun _ => β) h (eSplit.symm (s, t))` as
  -- `W_out t * wJ E_U (fun _ => β) (hEff' t) s`
  let W_out : ConfigSpace {v : V // v ∉ U} → ℝ := fun t =>
    Real.exp
      ((∑ e ∈ E_out, β * bond (eSplit.symm (fun _ => true, t)) e) +
        ∑ y : {v : V // v ∉ U}, h y.1 * spin (eSplit.symm (fun _ => true, t)) y.1)
  have hW_out_pos : ∀ t, 0 < W_out t := fun t => Real.exp_pos _
  have hfac : ∀ (s : ConfigSpace ↥U) (t : ConfigSpace {v : V // v ∉ U}),
      wJ E (fun _ => β) h (eSplit.symm (s, t)) =
        W_out t * wJ E_U (fun _ => β) (hEff' t) s := by
    intro s t
    unfold wJ
    dsimp only [W_out]
    rw [← Real.exp_add]
    congr 1
    rw [hE_split]
    have hspin_in : ∀ x : ↥U, spin (eSplit.symm (s, t)) x.1 = spin s x := by
      intro x
      unfold spin
      have hv : eSplit.symm (s, t) x.1 = s x := by
        simp [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, x.2]
      rw [hv]
    have hspin_out : ∀ y : {v : V // v ∉ U},
        spin (eSplit.symm (s, t)) y.1 = spin (eSplit.symm (fun _ => true, t)) y.1 := by
      intro y
      unfold spin
      have hv1 : eSplit.symm (s, t) y.1 = t y := by
        simp [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, y.2]
      have hv2 : eSplit.symm (fun _ => true, t) y.1 = t y := by
        simp [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, y.2]
      rw [hv1, hv2]
    have hin_eq :
        (∑ e ∈ E_in, β * bond (eSplit.symm (s, t)) e) = ∑ e ∈ E_U, β * bond s e := by
      rw [← himg_in, Finset.sum_image (Sym2.map.injective Subtype.val_injective).injOn]
      refine Finset.sum_congr rfl fun eb _ => ?_
      induction eb using Sym2.inductionOn with
      | _ a b =>
        simp only [Sym2.map_mk, bond_mk, hspin_in]
    have hout_eq :
        (∑ e ∈ E_out, β * bond (eSplit.symm (s, t)) e) =
          ∑ e ∈ E_out, β * bond (eSplit.symm (fun _ => true, t)) e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hall := (Finset.mem_filter.mp he).2
      induction e using Sym2.inductionOn with
      | _ a b =>
        have ha : a ∉ U := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∉ U := hall b (Sym2.mem_mk_right _ _)
        simp only [bond_mk, hspin_out ⟨a, ha⟩, hspin_out ⟨b, hb⟩]
    have hbdry_eq :
        (∑ e ∈ E_bdry, β * bond (eSplit.symm (s, t)) e) =
          ∑ x : ↥U, (β * ∑ e ∈ E_bdry.filter (fun e => x.1 ∈ e), outerSpin t e) * spin s x := by
      have hterm : ∀ e ∈ E_bdry,
          β * bond (eSplit.symm (s, t)) e =
            ∑ x : ↥U, if x.1 ∈ e then β * outerSpin t e * spin s x else 0 := by
        intro e he
        let x₀ : ↥U := (hbdry_pair e he).choose
        let y₀ : {v : V // v ∉ U} := (hbdry_pair e he).choose_spec.choose
        have heq : e = s(x₀.1, y₀.1) := (hbdry_pair e he).choose_spec.choose_spec
        rw [Finset.sum_eq_single x₀]
        · have hx0 : x₀.1 ∈ e := heq ▸ Sym2.mem_mk_left _ _
          rw [ite_eq_left hx0, heq, bond_mk, hspin_in x₀, hspin_out y₀]
          have houter : outerSpin t s(x₀.1, y₀.1) =
              spin (eSplit.symm (fun _ => true, t)) y₀.1 := by
            dsimp only [outerSpin]
            rw [← heq, dite_eq_left he]
          rw [houter]; ring
        · intro x _ hne
          rw [ite_eq_right]
          intro hxin
          rw [heq, Sym2.mem_iff] at hxin
          rcases hxin with h1 | h2
          · exact hne (Subtype.ext h1)
          · exact y₀.2 (h2 ▸ x.2)
        · intro h; exact absurd (Finset.mem_univ x₀) h
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    have hfield_split :
        (∑ v : V, h v * spin (eSplit.symm (s, t)) v) =
          (∑ x : ↥U, h x.1 * spin s x) +
            ∑ y : {v : V // v ∉ U}, h y.1 * spin (eSplit.symm (fun _ => true, t)) y.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v ∈ U)]
      congr 1
      · rw [Finset.sum_subtype (s := Finset.univ.filter (fun v : V => v ∈ U)) (p := (· ∈ U))
          (fun _ => by simp)]
        exact Finset.sum_congr rfl fun x _ => by rw [hspin_in x]
      · rw [Finset.sum_subtype (s := Finset.univ.filter (fun v : V => v ∉ U)) (p := (· ∉ U))
          (fun _ => by simp)]
        exact Finset.sum_congr rfl fun y _ => by rw [hspin_out y]
    rw [hin_eq, hout_eq, hbdry_eq, hfield_split]
    have hfieldU :
        (∑ x : ↥U, hEff' t x * spin s x) =
          (∑ x : ↥U, h x.1 * spin s x) +
            ∑ x : ↥U, (β * ∑ e ∈ E_bdry.filter (fun e => x.1 ∈ e), outerSpin t e) * spin s x := by
      dsimp only [hEff']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfieldU]
    ring
  -- Now average the conditional Holley inequality over `t`
  set M := expJ E_U (fun _ => β) h_U (fun s => spin s ⟨u, hu⟩)
  have hcond : ∀ t : ConfigSpace {v : V // v ∉ U},
      (∑ s : ConfigSpace ↥U, spin s ⟨u, hu⟩ * wJ E_U (fun _ => β) (hEff' t) s) ≤
        M * ZJ E_U (fun _ => β) (hEff' t) := by
    intro t
    have hmono := expJ_mono_field E_U (fun _ => β) (hEff' t) h_U (fun _ _ => hβ) (hEff_le t)
      (monotone_spin ⟨u, hu⟩)
    unfold expJ at hmono
    exact (div_le_iff₀ (ZJ_pos E_U (fun _ => β) (hEff' t))).mp hmono
  unfold expJ
  rw [div_le_iff₀ (ZJ_pos E (fun _ => β) h)]
  have hL :
      (∑ ω : ConfigSpace V, spin ω u * wJ E (fun _ => β) h ω) =
        ∑ t : ConfigSpace {v : V // v ∉ U},
          W_out t * ∑ s : ConfigSpace ↥U, spin s ⟨u, hu⟩ * wJ E_U (fun _ => β) (hEff' t) s := by
    rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsu : spin (eSplit.symm (s, t)) u = spin s ⟨u, hu⟩ := by
      unfold spin
      have hv : eSplit.symm (s, t) u = s ⟨u, hu⟩ := by
        simp [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hu]
      rw [hv]
    rw [hsu, hfac s t]; ring
  have hR :
      ZJ E (fun _ => β) h =
        ∑ t : ConfigSpace {v : V // v ∉ U}, W_out t * ZJ E_U (fun _ => β) (hEff' t) := by
    unfold ZJ
    rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hfac s t
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hmul := mul_le_mul_of_nonneg_left (hcond t) (hW_out_pos t).le
  linarith

/-- Nonnegativity of single-spin expectation under nonnegative couplings and nonnegative external
field. -/
lemma expJ_spin_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) {β : ℝ} (hβ : 0 ≤ β) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (u : V) :
    0 ≤ expJ E (fun _ => β) h (fun s => spin s u) := by
  have h0 : expJ E (fun _ => β) (fun _ => (0 : ℝ)) (fun s => spin s u) = 0 := by
    have hneg := expJ_spin_neg_field E (fun _ => β) (fun _ => (0 : ℝ)) u
    simp only [neg_zero] at hneg
    linarith
  have hmono := expJ_mono_field E (fun _ => β) (fun _ => 0) h (fun _ _ => hβ) hh (monotone_spin u)
  linarith

/-- The `+`-boundary external field on `boxVerts d n`: `β` times the number of lattice neighbors
outside `box d n`. -/
noncomputable def boxPlusField (d n : ℕ) (β : ℝ) (u : boxVerts d n) : ℝ :=
  β * (((bondFinsetTouch d n \ bondFinsetInternal d n).filter fun e => u.1 ∈ e).card : ℝ)

lemma boxPlusField_nonneg (d n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (u : boxVerts d n) :
    0 ≤ boxPlusField d n β u :=
  mul_nonneg hβ (Nat.cast_nonneg _)

/-- Exact identification of `fvWeight (plusField d) n (bondFinsetTouch d n) β 0` with the
inhomogeneous `wJ` weight on `boxGraph d n` under `boxPlusField d n β`. -/
lemma fvWeight_plus_eq_wJ (d n : ℕ) (β : ℝ) (τ : ConfigSpace (boxVerts d n)) :
    fvWeight (plusField d) n (bondFinsetTouch d n) β 0 τ =
      wJ (boxGraph d n).edgeFinset (fun _ => β) (boxPlusField d n β) τ := by
  classical
  unfold fvWeight fvEnergy wJ
  congr 1
  have hsub : bondFinsetInternal d n ⊆ bondFinsetTouch d n := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      unfold bondFinsetInternal bondPairsInternal at he
      obtain ⟨⟨u, v⟩, hp, hEq⟩ := Finset.mem_image.mp he
      obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_product, mem_boxFinset, mem_boxFinset] at huv
      rw [hbx_mem_bondFinsetTouch_iff]
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl huv.1⟩
      · exact ⟨hadj.symm, Or.inl huv.2⟩
  rw [← Finset.sum_sdiff hsub]
  have himg : Finset.image (edgeIncl d n) (boxGraph d n).edgeFinset = bondFinsetInternal d n := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [hbx_mem_image_edgeIncl_iff]
      unfold bondFinsetInternal bondPairsInternal
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_boxFinset,
        Prod.exists]
      constructor
      · rintro ⟨ha, hb, hadj⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hadj⟩, rfl⟩
      · rintro ⟨u, v, ⟨⟨hu, hv⟩, hadj⟩, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv, hadj⟩
        · exact ⟨hv, hu, hadj.symm⟩
  have hin :
      β * (∑ e ∈ bondFinsetInternal d n, bond (glue (plusField d) τ) e) =
        ∑ eb ∈ (boxGraph d n).edgeFinset, β * bond τ eb := by
    rw [← himg, Finset.sum_image (edgeIncl_injective d n).injOn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eb _ => ?_
    induction eb using Sym2.inductionOn with
    | _ a b =>
      simp only [edgeIncl, Sym2.map_mk, bond_mk, spin, glue_mem _ _ a.2, glue_mem _ _ b.2]
  have hbdry :
      β * (∑ e ∈ bondFinsetTouch d n \ bondFinsetInternal d n, bond (glue (plusField d) τ) e) =
        ∑ u : boxVerts d n, boxPlusField d n β u * spin τ u := by
    have hterm : ∀ e ∈ bondFinsetTouch d n \ bondFinsetInternal d n,
        bond (glue (plusField d) τ) e =
          ∑ u : boxVerts d n, if u.1 ∈ e then spin τ u else 0 := by
      intro e he
      obtain ⟨ht, hni⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [hbx_mem_bondFinsetTouch_iff] at ht
        obtain ⟨hadj, hab⟩ := ht
        have hnotboth : ¬ (a ∈ box d n ∧ b ∈ box d n) := by
          intro ⟨ha, hb⟩
          apply hni
          rw [← himg, hbx_mem_image_edgeIncl_iff]
          exact ⟨ha, hb, hadj⟩
        rcases hab with ha | hb
        · have hnb : b ∉ box d n := fun hb => hnotboth ⟨ha, hb⟩
          rw [Finset.sum_eq_single (⟨a, ha⟩ : boxVerts d n)]
          · have hsb : spin (glue (plusField d) τ) b = 1 := by
              simp [spin, glue_not_mem _ _ hnb, plusField]
            rw [ite_eq_left (Sym2.mem_mk_left _ _), bond_mk, hsb, mul_one]
            simp only [spin, glue_mem _ _ ha]
          · intro u _ hne
            rw [ite_eq_right]
            intro hmem
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · exact hne (Subtype.ext h1)
            · exact hnb (h2 ▸ u.2)
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hna : a ∉ box d n := fun ha => hnotboth ⟨ha, hb⟩
          rw [Finset.sum_eq_single (⟨b, hb⟩ : boxVerts d n)]
          · rw [ite_eq_left (Sym2.mem_mk_right _ _), bond_mk,
              spin_true _ (by rw [glue_not_mem _ _ hna]; rfl), one_mul]
            simp only [spin, glue_mem _ _ hb]
          · intro u _ hne
            rw [ite_eq_right]
            intro hmem
            rcases Sym2.mem_iff.mp hmem with h1 | h2
            · exact hna (h1 ▸ u.2)
            · exact hne (Subtype.ext h2)
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold boxPlusField
    ring
  rw [← hin, ← hbdry]
  ring

/-- Identification of single-spin expectations under `plusMeasure d n β 0` with `expJ` on
`boxGraph d n` under `boxPlusField d n β`. -/
lemma integral_plusMeasure_spin_eq_expJ (d n : ℕ) (β : ℝ) {x : Site d} (hx : x ∈ box d n) :
    (∫ s, spin s x ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d)))) =
      expJ (boxGraph d n).edgeFinset (fun _ => β) (boxPlusField d n β)
        (fun τ => spin τ ⟨x, hx⟩) := by
  classical
  unfold plusMeasure fvProbabilityMeasure
  simp only [ProbabilityMeasure.coe_mk]
  rw [fvMeasure, MeasureTheory.integral_finsetSum_measure]
  · simp_rw [MeasureTheory.integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (fvProb_nonneg _ _ _ _ _ _)]
    unfold fvProb fvZ expJ ZJ
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, fvWeight_plus_eq_wJ]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hsp : spin (glue (plusField d) τ) x = spin τ ⟨x, hx⟩ := by
      simp only [spin, glue_mem _ _ hx]
    rw [hsp]; ring
  · intro τ _
    refine Integrable.smul_measure ?_ (by simp)
    exact (continuous_spin_apply x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Subbox `+` magnetization bound on `ℤ^d`:** whenever `x + box d r ⊆ box d n`, the single-spin
expectation at `x` under `plusMeasure d n β 0` is bounded above by `fvMagnetization d β r` (and
below by `0`). -/
theorem plusMeasure_spin_le_fvMagnetization (d n r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {x : Site d} (hsub : ∀ z ∈ box d r, x + z ∈ box d n) :
    0 ≤ (∫ s, spin s x ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d)))) ∧
      (∫ s, spin s x ∂(plusMeasure d n β 0 : Measure (ConfigSpace (Site d)))) ≤
        fvMagnetization d β r := by
  classical
  have hx : x ∈ box d n := by
    have h0 := hsub (Ising.origin d) (origin_mem_box r)
    simpa [Ising.origin] using h0
  rw [integral_plusMeasure_spin_eq_expJ d n β hx]
  refine ⟨expJ_spin_nonneg _ hβ (boxPlusField_nonneg d n hβ) ⟨x, hx⟩, ?_⟩
  let U : Finset (boxVerts d n) := Finset.univ.filter fun v => v.1 - x ∈ box d r
  have hu : (⟨x, hx⟩ : boxVerts d n) ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
    exact origin_mem_box r
  have hstep := expJ_subbox_spin_le (boxGraph d n).edgeFinset hβ (boxPlusField d n β) U hu
  dsimp only at hstep
  refine hstep.trans ?_
  -- Identify the subbox `U` with `boxVerts d r` by translation `v ↦ v - x`
  let eTr : ↥U ≃ boxVerts d r :=
    { toFun := fun v => ⟨v.1.1 - x, (Finset.mem_filter.mp v.2).2⟩
      invFun := fun z => ⟨⟨x + z.1, hsub z.1 z.2⟩, by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
        exact z.2⟩
      left_inv := fun v => Subtype.ext (Subtype.ext (add_sub_cancel x v.1.1))
      right_inv := fun z => Subtype.ext (add_sub_cancel_left x z.1) }
  let E_U : Finset (Sym2 ↥U) :=
    Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ (boxGraph d n).edgeFinset
  let h_U : ↥U → ℝ := fun v =>
    boxPlusField d n β v.1 +
      β * (((boxGraph d n).edgeFinset.filter fun e => v.1 ∈ e ∧ ∃ w ∈ e, w ∉ U).card : ℝ)
  have hE_map : E_U.image (Sym2.map eTr) = (boxGraph d r).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_image, boxGraph, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨eb, heb, hEq⟩
        induction eb using Sym2.inductionOn with
        | _ p q =>
          simp only [E_U, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heb
          change (hypercubicLattice d).Adj p.1.1 q.1.1 at heb
          rw [Sym2.map_mk] at hEq
          have hsh : (hypercubicLattice d).Adj (p.1.1 - x) (q.1.1 - x) := by
            rw [hypercubicLattice_adj] at heb ⊢
            convert heb using 2 with i
            congr 1; simp only [Pi.sub_apply]; ring
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hsh
          · rw [← h1, ← h2]; exact hsh.symm
      · intro hadj
        refine ⟨s(eTr.symm a, eTr.symm b), ?_, by simp⟩
        simp only [E_U, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        change (hypercubicLattice d).Adj (x + a.1) (x + b.1)
        rw [hypercubicLattice_adj] at hadj ⊢
        convert hadj using 2 with i
        congr 1; simp only [Pi.add_apply]; ring
  have hfield_eq : ∀ v : ↥U, h_U v = boxPlusField d r β (eTr v) := by
    intro v
    dsimp only [h_U]
    unfold boxPlusField
    rw [← mul_add]
    congr 1
    norm_cast
    -- Count lattice neighbors of `v.1.1` outside `x + box d r`
    let S_out1 := (bondFinsetTouch d n \ bondFinsetInternal d n).filter fun e => v.1.1 ∈ e
    let S_out2 := (boxGraph d n).edgeFinset.filter fun e => v.1 ∈ e ∧ ∃ w ∈ e, w ∉ U
    let S_r := (bondFinsetTouch d r \ bondFinsetInternal d r).filter fun e => (eTr v).1 ∈ e
    -- Both `S_out1.card + S_out2.card` and `S_r.card` count the lattice neighbors of `v.1.1`
    -- outside `x + box d r` (resp. of `v.1.1 - x` outside `box d r`)
    let N_out : Finset (Site d) :=
      ((boxFinset d (n + 1)).filter fun w => (hypercubicLattice d).Adj v.1.1 w ∧ w - x ∉ box d r)
    let N_out1 : Finset (Site d) :=
      ((boxFinset d (n + 1)).filter fun w => (hypercubicLattice d).Adj v.1.1 w ∧ w ∉ box d n)
    let N_out2 : Finset (Site d) :=
      ((boxFinset d (n + 1)).filter fun w =>
        (hypercubicLattice d).Adj v.1.1 w ∧ w ∈ box d n ∧ w - x ∉ box d r)
    have hdisjN : Disjoint N_out1 N_out2 := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2.1
    have hunionN : N_out1 ∪ N_out2 = N_out := by
      ext w
      simp only [N_out1, N_out2, N_out, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hw, hadj, hnotn⟩ | ⟨hw, hadj, _, hnotr⟩)
        · refine ⟨hw, hadj, fun hr => hnotn ?_⟩
          have h1 := hsub (w - x) hr
          rwa [add_sub_cancel] at h1
        · exact ⟨hw, hadj, hnotr⟩
      · rintro ⟨hw, hadj, hnotr⟩
        by_cases hwn : w ∈ box d n
        · exact Or.inr ⟨hw, hadj, hwn, hnotr⟩
        · exact Or.inl ⟨hw, hadj, hwn⟩
    have hpair_eq : ∀ {α : Type} {e : Sym2 α} {u w : α},
        u ∈ e → w ∈ e → w ≠ u → e = s(u, w) := fun {α e u w} hu hw hne => by
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw with h1 | h2
        · exact absurd h1 hne
        · rw [h2]
        · rw [h1, Sym2.eq_swap]
        · exact absurd h2 hne
    have hcard1 : S_out1.card = N_out1.card := by
      refine Finset.card_bij (fun e he =>
        (by
          have h1 := (Finset.mem_filter.mp he).1
          have h2 := (Finset.mem_filter.mp he).2
          have hex : ∃ w : Site d, w ∈ e ∧ w ≠ v.1.1 := by
            induction e using Sym2.inductionOn with
            | _ a b =>
              have hadj := (hbx_mem_bondFinsetTouch_iff d n a b).mp (Finset.mem_sdiff.mp h1).1
              rcases Sym2.mem_iff.mp h2 with rfl | rfl
              · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
              · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩
          exact hex.choose)) ?_ ?_ ?_
      · intro e he
        set hex : ∃ w : Site d, w ∈ e ∧ w ≠ v.1.1 := by
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hadj := (hbx_mem_bondFinsetTouch_iff d n a b).mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
            · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
            · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩
        set w := hex.choose
        have heq : e = s(v.1.1, w) :=
          hpair_eq (Finset.mem_filter.mp he).2 hex.choose_spec.1 hex.choose_spec.2
        have hsd := (Finset.mem_filter.mp he).1
        rw [heq] at hsd
        have hadj := ((hbx_mem_bondFinsetTouch_iff d n v.1.1 w).mp (Finset.mem_sdiff.mp hsd).1).1
        have hnotn : w ∉ box d n := by
          intro hwn
          apply (Finset.mem_sdiff.mp hsd).2
          unfold bondFinsetInternal bondPairsInternal
          exact Finset.mem_image.mpr ⟨(v.1.1, w),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_boxFinset.mpr v.1.2, mem_boxFinset.mpr hwn⟩, hadj⟩, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨mem_boxFinset.mpr (ccb_adj_mem_box_succ hadj v.1.2), hadj, hnotn⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have hmk : ∀ e (he : e ∈ S_out1), e = s(v.1.1,
            (by
              induction e using Sym2.inductionOn with
              | _ a b =>
                have hadj := (hbx_mem_bondFinsetTouch_iff d n a b).mp
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
                rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
                · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
                · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩ :
              ∃ w : Site d, w ∈ e ∧ w ≠ v.1.1).choose) := by
          intro e he
          set hex : ∃ w : Site d, w ∈ e ∧ w ≠ v.1.1 := by
            induction e using Sym2.inductionOn with
            | _ a b =>
              have hadj := (hbx_mem_bondFinsetTouch_iff d n a b).mp
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
              rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
              · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
              · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩
          exact hpair_eq (Finset.mem_filter.mp he).2 hex.choose_spec.1 hex.choose_spec.2
        rw [hmk e₁ he₁, hmk e₂ he₂, hEq]
      · intro w hw
        obtain ⟨_, hadj, hnotn⟩ := Finset.mem_filter.mp hw
        have heS : s(v.1.1, w) ∈ S_out1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
          · exact (hbx_mem_bondFinsetTouch_iff d n v.1.1 w).mpr ⟨hadj, Or.inl v.1.2⟩
          · intro hin
            unfold bondFinsetInternal bondPairsInternal at hin
            obtain ⟨⟨a, b⟩, hp, hEq⟩ := Finset.mem_image.mp hin
            have hab := (Finset.mem_filter.mp hp).1
            rw [Finset.mem_product, mem_boxFinset, mem_boxFinset] at hab
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hnotn hab.2
            · exact hnotn hab.1
        refine ⟨s(v.1.1, w), heS, ?_⟩
        set hex : ∃ z : Site d, z ∈ s(v.1.1, w) ∧ z ≠ v.1.1 := by
          have hadj' := (hbx_mem_bondFinsetTouch_iff d n v.1.1 w).mp
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp heS).1).1
          exact ⟨w, Sym2.mem_mk_right _ _, hadj'.1.ne.symm⟩
        rcases Sym2.mem_iff.mp hex.choose_spec.1 with h1 | h2
        · exact absurd h1 hex.choose_spec.2
        · exact h2
    have hcard2 : S_out2.card = N_out2.card := by
      refine Finset.card_bij (fun e he =>
        (Finset.mem_filter.mp he).2.2.choose.1) ?_ ?_ ?_
      · intro e he
        obtain ⟨heG, hv_in, hex⟩ := Finset.mem_filter.mp he
        set w := hex.choose
        have hwe : w ∈ e := hex.choose_spec.1
        have hwU : w ∉ U := hex.choose_spec.2
        have hne : w ≠ v.1 := fun h => hwU (h ▸ v.2)
        have heq : e = s(v.1, w) := hpair_eq hv_in hwe hne
        rw [heq, SimpleGraph.mem_edgeFinset] at heG
        have hnotr : w.1 - x ∉ box d r := by
          intro hr
          exact hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
        exact Finset.mem_filter.mpr
          ⟨mem_boxFinset.mpr (box_subset_succ d n w.2), heG, w.2, hnotr⟩
      · intro e₁ he₁ e₂ he₂ hEq
        have hmk : ∀ e (he : e ∈ S_out2),
            e = s(v.1, (Finset.mem_filter.mp he).2.2.choose) := by
          intro e he
          obtain ⟨_, hv_in, hex⟩ := Finset.mem_filter.mp he
          have hne : hex.choose ≠ v.1 := fun h => hex.choose_spec.2 (h ▸ v.2)
          exact hpair_eq hv_in hex.choose_spec.1 hne
        rw [hmk e₁ he₁, hmk e₂ he₂, Subtype.ext hEq]
      · intro w hw
        obtain ⟨_, hadj, hwn, hnotr⟩ := Finset.mem_filter.mp hw
        let wb : boxVerts d n := ⟨w, hwn⟩
        have hwbU : wb ∉ U := fun h => hnotr (Finset.mem_filter.mp h).2
        have heS : s(v.1, wb) ∈ S_out2 :=
          Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left _ _,
            ⟨wb, Sym2.mem_mk_right _ _, hwbU⟩⟩
        refine ⟨s(v.1, wb), heS, ?_⟩
        set hex := (Finset.mem_filter.mp heS).2.2
        rcases Sym2.mem_iff.mp hex.choose_spec.1 with h1 | h2
        · exact absurd (h1.symm ▸ v.2) hex.choose_spec.2
        · exact congrArg Subtype.val h2
    have hcard_r : S_r.card = N_out.card := by
      refine Finset.card_bij (fun e he =>
        x + (by
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hadj := (hbx_mem_bondFinsetTouch_iff d r a b).mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
            · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
            · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩ :
          ∃ z : Site d, z ∈ e ∧ z ≠ (eTr v).1).choose) ?_ ?_ ?_
      · intro e he
        set hex : ∃ z : Site d, z ∈ e ∧ z ≠ (eTr v).1 := by
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hadj := (hbx_mem_bondFinsetTouch_iff d r a b).mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
            · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
            · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩
        set z := hex.choose
        have heq : e = s((eTr v).1, z) :=
          hpair_eq (Finset.mem_filter.mp he).2 hex.choose_spec.1 hex.choose_spec.2
        have hsd := (Finset.mem_filter.mp he).1
        rw [heq] at hsd
        have hadj_z := ((hbx_mem_bondFinsetTouch_iff d r (eTr v).1 z).mp
          (Finset.mem_sdiff.mp hsd).1).1
        have hnotr : z ∉ box d r := by
          intro hz
          apply (Finset.mem_sdiff.mp hsd).2
          unfold bondFinsetInternal bondPairsInternal
          exact Finset.mem_image.mpr ⟨((eTr v).1, z),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_boxFinset.mpr (eTr v).2, mem_boxFinset.mpr hz⟩, hadj_z⟩, rfl⟩
        have hadj_xz : (hypercubicLattice d).Adj v.1.1 (x + z) := by
          rw [hypercubicLattice_adj] at hadj_z ⊢
          convert hadj_z using 2 with i
          change (v.1.1 i - (x i + z i)).natAbs = ((v.1.1 i - x i) - z i).natAbs
          congr 1; ring
        refine Finset.mem_filter.mpr
          ⟨mem_boxFinset.mpr (ccb_adj_mem_box_succ hadj_xz v.1.2), hadj_xz, ?_⟩
        rwa [add_sub_cancel_left]
      · intro e₁ he₁ e₂ he₂ hEq
        have hEq' := add_left_cancel hEq
        have hmk : ∀ e (he : e ∈ S_r), e = s((eTr v).1,
            (by
              induction e using Sym2.inductionOn with
              | _ a b =>
                have hadj := (hbx_mem_bondFinsetTouch_iff d r a b).mp
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
                rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
                · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
                · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩ :
              ∃ z : Site d, z ∈ e ∧ z ≠ (eTr v).1).choose) := by
          intro e he
          set hex : ∃ z : Site d, z ∈ e ∧ z ≠ (eTr v).1 := by
            induction e using Sym2.inductionOn with
            | _ a b =>
              have hadj := (hbx_mem_bondFinsetTouch_iff d r a b).mp
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
              rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
              · exact ⟨b, Sym2.mem_mk_right _ _, hadj.1.ne.symm⟩
              · exact ⟨a, Sym2.mem_mk_left _ _, hadj.1.ne⟩
          exact hpair_eq (Finset.mem_filter.mp he).2 hex.choose_spec.1 hex.choose_spec.2
        rw [hmk e₁ he₁, hmk e₂ he₂, hEq']
      · intro w hw
        obtain ⟨_, hadj, hnotr⟩ := Finset.mem_filter.mp hw
        have hadj_r : (hypercubicLattice d).Adj (eTr v).1 (w - x) := by
          rw [hypercubicLattice_adj] at hadj ⊢
          convert hadj using 2 with i
          change ((v.1.1 i - x i) - (w i - x i)).natAbs = (v.1.1 i - w i).natAbs
          congr 1; ring
        have heS : s((eTr v).1, w - x) ∈ S_r := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
          · exact (hbx_mem_bondFinsetTouch_iff d r (eTr v).1 (w - x)).mpr
              ⟨hadj_r, Or.inl (eTr v).2⟩
          · intro hin
            unfold bondFinsetInternal bondPairsInternal at hin
            obtain ⟨⟨a, b⟩, hp, hEq⟩ := Finset.mem_image.mp hin
            have hab := (Finset.mem_filter.mp hp).1
            rw [Finset.mem_product, mem_boxFinset, mem_boxFinset] at hab
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hnotr hab.2
            · exact hnotr hab.1
        refine ⟨s((eTr v).1, w - x), heS, ?_⟩
        set hex : ∃ z : Site d, z ∈ s((eTr v).1, w - x) ∧ z ≠ (eTr v).1 := by
          have hadj' := (hbx_mem_bondFinsetTouch_iff d r (eTr v).1 (w - x)).mp
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp heS).1).1
          exact ⟨w - x, Sym2.mem_mk_right _ _, hadj'.1.ne.symm⟩
        rcases Sym2.mem_iff.mp hex.choose_spec.1 with h1 | h2
        · exact absurd h1 hex.choose_spec.2
        · rw [h2, add_sub_cancel]
    calc
      S_out1.card + S_out2.card = N_out1.card + N_out2.card := by rw [hcard1, hcard2]
      _ = (N_out1 ∪ N_out2).card := (Finset.card_union_of_disjoint hdisjN).symm
      _ = N_out.card := by rw [hunionN]
      _ = S_r.card := hcard_r.symm
  -- Transport `expJ E_U (fun _ => β) h_U (spin · ⟨⟨x, hx⟩, hu⟩)` to `boxGraph d r` via `eTr`
  have htr : expJ E_U (fun _ => β) h_U (fun s => spin s ⟨⟨x, hx⟩, hu⟩) =
      expJ (boxGraph d r).edgeFinset (fun _ => β) (boxPlusField d r β)
        (fun s => spin s ⟨Ising.origin d, origin_mem_box r⟩) := by
    let eCfg : ConfigSpace ↥U ≃ ConfigSpace (boxVerts d r) :=
      Equiv.arrowCongr eTr (Equiv.refl Bool)
    have hwJ_tr : ∀ s : ConfigSpace ↥U,
        wJ (boxGraph d r).edgeFinset (fun _ => β) (boxPlusField d r β) (eCfg s) =
          wJ E_U (fun _ => β) h_U s := by
      intro s
      unfold wJ
      congr 1
      congr 1
      · rw [← hE_map, Finset.sum_image (Sym2.map.injective eTr.injective).injOn]
        refine Finset.sum_congr rfl fun eb _ => ?_
        induction eb using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.map_mk, bond_mk, spin, eCfg, Equiv.arrowCongr_apply,
            Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
      · rw [← eTr.sum_comp]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hfield_eq v]
        simp only [spin, eCfg, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          Equiv.symm_apply_apply]
    unfold expJ ZJ
    rw [← eCfg.sum_comp, ← eCfg.sum_comp]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hwJ_tr s]
      have h0 : eTr ⟨⟨x, hx⟩, hu⟩ = ⟨Ising.origin d, origin_mem_box r⟩ :=
        Subtype.ext (sub_self x)
      rw [← h0]
      simp only [spin, eCfg, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
        Equiv.symm_apply_apply]
    · exact Finset.sum_congr rfl fun s _ => (hwJ_tr s).symm
  rw [htr, ← integral_plusMeasure_spin_eq_expJ d r β (origin_mem_box r)]
  rfl

/-- Convergence `fvMagnetization d β n → magnetization d β` for all `d ≥ 1` and `β > 0`. -/
lemma fvMagnetization_tendsto_magnetization (d : ℕ) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fvMagnetization d β) atTop (𝓝 (magnetization d β)) := by
  have hp : 0 < pOfBeta β := pOfBeta_pos hβ
  have hp1 : pOfBeta β < 1 := pOfBeta_lt_one β
  rw [Ising.mfc_magPercoId d hd (IsingFK.hbx_hisingBox d) β hβ hp hp1]
  refine (mfc_boxBoundaryConnProfile_succ_tendsto hp hp1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (mfc_fvMagnetization_eq_profile_succ d β hp hp1 (by norm_num : (0 : ℝ) < 2) hd hn
    (IsingFK.hbx_hisingBox d β hβ n hn)).symm

/-- **Agreement of critical `+` and `-` states (`d ≥ 3`):**
at `β_c(d)`, the infinite-volume plus and minus states coincide. -/
theorem plusState_eq_minusState_at_betaC (hd : 2 < d) :
    (plusState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) =
      (minusState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) := by
  classical
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  set β := Ising.betaC d
  have hmag0 : magnetization d β = 0 := ising_magnetization_betaC_eq_zero hd
  have hfv0 : Tendsto (fvMagnetization d β) atTop (𝓝 0) := by
    rw [← hmag0]
    exact fvMagnetization_tendsto_magnetization d (by omega) hβ
  -- Step 1: `minusState ≼c plusState`
  have hdom_clopen :
      (minusState d β 0 : Measure (ConfigSpace (Site d))) ≼c
        (plusState d β 0 : Measure (ConfigSpace (Site d))) :=
    (gsi_infinite_volume_sandwich β 0 hβ.le le_rfl _ (plusState_isDLR β 0)).1
  have hdom : ∀ (F : Finset (Site d)) (B : Set (ConfigSpace F)), IsUpperSet B →
      (minusState d β 0 : Measure _).real
        ((Finset.restrict F : ConfigSpace (Site d) → ConfigSpace F) ⁻¹' B) ≤
      (plusState d β 0 : Measure _).real
        ((Finset.restrict F : ConfigSpace (Site d) → ConfigSpace F) ⁻¹' B) := by
    intro F B hBinc
    have hcont : Continuous (Finset.restrict F : ConfigSpace (Site d) → ConfigSpace F) :=
      continuous_pi fun x => continuous_apply x.1
    have hcl : IsClopen ((Finset.restrict F : ConfigSpace (Site d) → ConfigSpace F) ⁻¹' B) :=
      ⟨(isClosed_discrete B).preimage hcont, (isOpen_discrete B).preimage hcont⟩
    have hup : IsUpperSet ((Finset.restrict F : ConfigSpace (Site d) → ConfigSpace F) ⁻¹' B) :=
      fun _ _ hle hmem => hBinc (fun i => hle i.1) hmem
    exact hdom_clopen _ hcl hup
  -- Step 2: every site `x : Site d` has zero magnetization under both `plusState` and `minusState`
  have hspin_plus : ∀ x : Site d,
      ∫ s, spin s x ∂(plusState d β 0 : Measure (ConfigSpace (Site d))) = 0 := by
    intro x
    obtain ⟨R, hR⟩ := finite_subset_box ({x} : Set (Site d)) (Set.toFinite _)
    have hxR : x ∈ box d R := hR (by simp)
    obtain ⟨φ, hφ, hconv⟩ := plusState_isInfiniteVolumeState d β 0
    let fB : BoundedContinuousFunction (ConfigSpace (Site d)) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun s => spin s x, continuous_spin_apply x⟩ 2
        (fun s t => by
          rw [Real.dist_eq]
          have h1 := abs_spin_le_one s x
          have h2 := abs_spin_le_one t x
          calc
            |spin s x - spin t x| ≤ |spin s x| + |spin t x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num)
    have hlim : Tendsto (fun k => ∫ s, spin s x ∂(plusMeasure d (φ k) β 0 : Measure _))
        atTop (𝓝 (∫ s, spin s x ∂(plusState d β 0 : Measure _))) :=
      hconv.tendsto_integral fB
    have hge0 : 0 ≤ ∫ s, spin s x ∂(plusState d β 0 : Measure _) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop R)] with k hk
      have hsub : ∀ z ∈ box d (φ k - R), x + z ∈ box d (φ k) := fun z hz i => by
        change (x i + z i).natAbs ≤ φ k
        have h1 : (x i).natAbs ≤ R := hxR i
        have h2 : (z i).natAbs ≤ φ k - R := hz i
        have htri : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
        omega
      exact (plusMeasure_spin_le_fvMagnetization d (φ k) (φ k - R) hβ.le hsub).1
    have hle0 : ∫ s, spin s x ∂(plusState d β 0 : Measure _) ≤ 0 := by
      have hsub_lim : Tendsto (fun k => fvMagnetization d β (φ k - R)) atTop (𝓝 0) :=
        hfv0.comp (tendsto_sub_atTop_nat R |>.comp hφ.tendsto_atTop)
      refine le_of_tendsto_of_tendsto hlim hsub_lim ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop R)] with k hk
      have hsub : ∀ z ∈ box d (φ k - R), x + z ∈ box d (φ k) := fun z hz i => by
        change (x i + z i).natAbs ≤ φ k
        have h1 : (x i).natAbs ≤ R := hxR i
        have h2 : (z i).natAbs ≤ φ k - R := hz i
        have htri : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
        omega
      exact (plusMeasure_spin_le_fvMagnetization d (φ k) (φ k - R) hβ.le hsub).2
    linarith
  have hspin_minus : ∀ x : Site d,
      ∫ s, spin s x ∂(minusState d β 0 : Measure (ConfigSpace (Site d))) = 0 := by
    intro x
    obtain ⟨R, hR⟩ := finite_subset_box ({x} : Set (Site d)) (Set.toFinite _)
    have hxR : x ∈ box d R := hR (by simp)
    obtain ⟨φ, hφ, hconv⟩ := minusState_isInfiniteVolumeState d β 0
    let fB : BoundedContinuousFunction (ConfigSpace (Site d)) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun s => spin s x, continuous_spin_apply x⟩ 2
        (fun s t => by
          rw [Real.dist_eq]
          have h1 := abs_spin_le_one s x
          have h2 := abs_spin_le_one t x
          calc
            |spin s x - spin t x| ≤ |spin s x| + |spin t x| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num)
    have hlim : Tendsto (fun k => ∫ s, spin s x ∂(minusMeasure d (φ k) β 0 : Measure _))
        atTop (𝓝 (∫ s, spin s x ∂(minusState d β 0 : Measure _))) :=
      hconv.tendsto_integral fB
    have hneg_eq : ∀ n, (∫ s, spin s x ∂(minusMeasure d n β 0 : Measure _)) =
        -(∫ s, spin s x ∂(plusMeasure d n β 0 : Measure _)) := by
      intro n
      have hmap := map_minusMeasure_eq_plusMeasure (d := d) n β
      rw [← hmap, integral_map measurable_flipConfig.aemeasurable
        (continuous_spin_apply x).aestronglyMeasurable]
      simp_rw [spin_flipConfig]
      rw [integral_neg, neg_neg]
    have hle0 : ∫ s, spin s x ∂(minusState d β 0 : Measure _) ≤ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop R)] with k hk
      rw [hneg_eq]
      have hsub : ∀ z ∈ box d (φ k - R), x + z ∈ box d (φ k) := fun z hz i => by
        change (x i + z i).natAbs ≤ φ k
        have h1 : (x i).natAbs ≤ R := hxR i
        have h2 : (z i).natAbs ≤ φ k - R := hz i
        have htri : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
        omega
      linarith [(plusMeasure_spin_le_fvMagnetization d (φ k) (φ k - R) hβ.le hsub).1]
    have hge0 : 0 ≤ ∫ s, spin s x ∂(minusState d β 0 : Measure _) := by
      have hsub_lim : Tendsto (fun k => -fvMagnetization d β (φ k - R)) atTop (𝓝 0) := by
        simpa using (hfv0.comp (tendsto_sub_atTop_nat R |>.comp hφ.tendsto_atTop)).neg
      refine le_of_tendsto_of_tendsto hsub_lim hlim ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop R)] with k hk
      rw [hneg_eq]
      have hsub : ∀ z ∈ box d (φ k - R), x + z ∈ box d (φ k) := fun z hz i => by
        change (x i + z i).natAbs ≤ φ k
        have h1 : (x i).natAbs ≤ R := hxR i
        have h2 : (z i).natAbs ≤ φ k - R := hz i
        have htri : (x i + z i).natAbs ≤ (x i).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
        omega
      linarith [(plusMeasure_spin_le_fvMagnetization d (φ k) (φ k - R) hβ.le hsub).2]
    linarith
  have hspin_to_prob : ∀ (μ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ] (x : Site d),
      ∫ s, spin s x ∂μ = 2 * μ.real {s | s x = true} - 1 := by
    intro μ _ x
    have hmeas : MeasurableSet {s : ConfigSpace (Site d) | s x = true} := by
      change MeasurableSet ((fun s : ConfigSpace (Site d) => s x) ⁻¹' {true})
      exact (measurable_pi_apply x) MeasurableSet.of_discrete
    have hpt : (fun s : ConfigSpace (Site d) => spin s x) =
        fun s =>
          2 * ({s : ConfigSpace (Site d) | s x = true}.indicator (1 : ConfigSpace (Site d) → ℝ) s)
            - 1 := by
      funext s
      by_cases hs : s x = true
      · rw [Set.indicator_of_mem hs]; simp [spin, hs]; norm_num
      · rw [Set.indicator_of_notMem hs]; simp [spin, hs]
    have hint : Integrable (fun s : ConfigSpace (Site d) =>
        2 * ({s : ConfigSpace (Site d) | s x = true}.indicator
          (1 : ConfigSpace (Site d) → ℝ) s)) μ :=
      ((integrable_const (1 : ℝ)).indicator hmeas).const_mul 2
    rw [hpt, integral_sub hint (integrable_const 1), integral_const_mul,
      integral_indicator_one hmeas, integral_const, probReal_univ (μ := μ), smul_eq_mul, mul_one]
  have hmarg : ∀ x : Site d,
      (minusState d β 0 : Measure (ConfigSpace (Site d))).real {s | s x = true} =
      (plusState d β 0 : Measure (ConfigSpace (Site d))).real {s | s x = true} := by
    intro x
    have h1 := hspin_minus x
    have h2 := hspin_plus x
    rw [hspin_to_prob] at h1 h2
    linarith
  exact (infiniteMeasure_eq_of_cylinderDom_of_edgeMarg_eq _ _ hdom hmarg).symm

/-- **Uniqueness of the critical Ising Gibbs state (`d ≥ 3`):**
every zero-field DLR probability state at `β_c(d)` coincides with `plusState d (Ising.betaC d) 0`.
-/
theorem ising_gibbs_unique_at_betaC (hd : 2 < d)
    (μ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ]
    (hμ : IsDLRState d (Ising.betaC d) 0 μ) :
    μ = (plusState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) := by
  have hβ := ising_betaC_pos_of_two_le (by omega : 2 ≤ d)
  have hphase := plusState_eq_minusState_at_betaC hd
  rw [gsi_gibbs_unique_of_phases_eq (Ising.betaC d) 0 hβ.le le_rfl μ hμ hphase, ← hphase]

/-- **Uniqueness of the 3D critical Ising Gibbs state:**
every zero-field DLR probability state at `β_c(3)` coincides with `plusState 3 (Ising.betaC 3) 0`.
-/
theorem ising_gibbs_unique_at_betaC_three
    (μ : Measure (ConfigSpace (Site 3))) [IsProbabilityMeasure μ]
    (hμ : IsDLRState 3 (Ising.betaC 3) 0 μ) :
    μ = (plusState 3 (Ising.betaC 3) 0 : Measure (ConfigSpace (Site 3))) :=
  ising_gibbs_unique_at_betaC (by norm_num) μ hμ

/-- **Elementary high-temperature partition function domination:** for any finite graph `(V, E)`,
nonnegative couplings `J ≥ 0`, nonnegative field `h ≥ 0`, and any vertex bipartition `U`,
`ZJ E J (dobrushinField U h) ≤ ZJ E J h`. -/
lemma ZJ_dobrushinField_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (U : V → Prop) [DecidablePred U] (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ZJ E J (dobrushinField U h) ≤ ZJ E J h := by
  classical
  -- Helper identity: for `σ ∈ {-1, +1}`, `exp(a * σ) = cosh a + sinh a * σ`
  have hexp_pm : ∀ (a σ : ℝ), σ = 1 ∨ σ = -1 →
      Real.exp (a * σ) = Real.cosh a + Real.sinh a * σ := by
    intro a σ hσ
    rcases hσ with rfl | rfl
    · rw [mul_one, mul_one, Real.cosh_add_sinh]
    · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have hspin_pm : ∀ (s : ConfigSpace V) (x : V), spin s x = 1 ∨ spin s x = -1 := fun s x => by
    unfold spin; cases s x <;> simp
  have hbond_pm : ∀ (s : ConfigSpace V) (e : Sym2 V), bond s e = 1 ∨ bond s e = -1 := fun s e => by
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [bond_mk]
      rcases hspin_pm s x with h1 | h1 <;> rcases hspin_pm s y with h2 | h2 <;>
        simp [h1, h2]
  -- Expand `ZJ E J f` over `(A ⊆ E, B ⊆ univ)` as coefficients times
  -- `∑ s, (∏ e ∈ A, bond s e) * (∏ x ∈ B, spin s x)`
  have hZJ_expand : ∀ f : V → ℝ,
      ZJ E J f =
        ∑ A ∈ E.powerset, ∑ B ∈ (Finset.univ : Finset V).powerset,
          ((∏ e ∈ A, Real.sinh (J e)) * (∏ e ∈ E \ A, Real.cosh (J e))) *
          ((∏ x ∈ B, Real.sinh (f x)) * (∏ x ∈ Finset.univ \ B, Real.cosh (f x))) *
          (∑ s : ConfigSpace V, (∏ e ∈ A, bond s e) * (∏ x ∈ B, spin s x)) := by
    intro f
    have hw : ∀ s : ConfigSpace V,
        wJ E J f s =
          (∑ A ∈ E.powerset,
            (∏ e ∈ A, Real.sinh (J e)) * (∏ e ∈ E \ A, Real.cosh (J e)) *
              (∏ e ∈ A, bond s e)) *
          (∑ B ∈ (Finset.univ : Finset V).powerset,
            (∏ x ∈ B, Real.sinh (f x)) * (∏ x ∈ Finset.univ \ B, Real.cosh (f x)) *
              (∏ x ∈ B, spin s x)) := by
      intro s
      unfold wJ
      rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
      congr 1
      · calc
          ∏ e ∈ E, Real.exp (J e * bond s e)
              = ∏ e ∈ E, (Real.sinh (J e) * bond s e + Real.cosh (J e)) := by
                refine Finset.prod_congr rfl fun e _ => ?_
                rw [hexp_pm (J e) (bond s e) (hbond_pm s e), add_comm]
          _ = ∑ A ∈ E.powerset,
                (∏ e ∈ A, (Real.sinh (J e) * bond s e)) * (∏ e ∈ E \ A, Real.cosh (J e)) :=
                Finset.prod_add _ _ E
          _ = ∑ A ∈ E.powerset,
                (∏ e ∈ A, Real.sinh (J e)) * (∏ e ∈ E \ A, Real.cosh (J e)) *
                  (∏ e ∈ A, bond s e) := by
                refine Finset.sum_congr rfl fun A _ => ?_
                rw [Finset.prod_mul_distrib]; ring
      · calc
          ∏ x : V, Real.exp (f x * spin s x)
              = ∏ x : V, (Real.sinh (f x) * spin s x + Real.cosh (f x)) := by
                refine Finset.prod_congr rfl fun x _ => ?_
                rw [hexp_pm (f x) (spin s x) (hspin_pm s x), add_comm]
          _ = ∑ B ∈ (Finset.univ : Finset V).powerset,
                (∏ x ∈ B, (Real.sinh (f x) * spin s x)) *
                  (∏ x ∈ Finset.univ \ B, Real.cosh (f x)) :=
                Finset.prod_add _ _ Finset.univ
          _ = ∑ B ∈ (Finset.univ : Finset V).powerset,
                (∏ x ∈ B, Real.sinh (f x)) * (∏ x ∈ Finset.univ \ B, Real.cosh (f x)) *
                  (∏ x ∈ B, spin s x) := by
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [Finset.prod_mul_distrib]; ring
    unfold ZJ
    simp_rw [hw, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  -- Nonnegativity of every spin-moment sum `∑ s, (∏ e ∈ A, bond s e) * (∏ x ∈ B, spin s x)`
  have hmom_nn : ∀ (A : Finset (Sym2 V)) (B : Finset V),
      0 ≤ ∑ s : ConfigSpace V, (∏ e ∈ A, bond s e) * (∏ x ∈ B, spin s x) := by
    intro A B
    let mult : V → Sym2 V → ℕ := fun x e =>
      e.lift ⟨fun a b => (if x = a then 1 else 0) + (if x = b then 1 else 0),
        fun _ _ => add_comm _ _⟩
    let deg : V → ℕ := fun x =>
      (A.sum fun e => mult x e) + (if x ∈ B then 1 else 0)
    have hprod_eq : ∀ s : ConfigSpace V,
        (∏ e ∈ A, bond s e) * (∏ x ∈ B, spin s x) = ∏ x : V, (spin s x) ^ (deg x) := by
      intro s
      have hA : ∏ e ∈ A, bond s e = ∏ x : V, (spin s x) ^ (A.sum fun e => mult x e) := by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert e A' he ih =>
          rw [Finset.prod_insert he, ih]
          simp_rw [Finset.sum_insert he, pow_add, Finset.prod_mul_distrib]
          congr 1
          induction e using Sym2.inductionOn with
          | _ a b =>
            rw [bond_mk]
            by_cases hab : a = b
            · subst hab
              rw [Finset.prod_eq_single a]
              · simp [mult, sq]
              · intro x _ hne
                have hc : mult x s(a, a) = 0 := by simp [mult, hne]
                rw [hc, pow_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
                ← Finset.mul_prod_erase (Finset.univ.erase a) _
                  (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
              have hca : mult a s(a, b) = 1 := by simp [mult, hab]
              have hcb : mult b s(a, b) = 1 := by simp [mult, Ne.symm hab]
              have hrest :
                  ∏ x ∈ (Finset.univ.erase a).erase b, (spin s x) ^ mult x s(a, b) = 1 := by
                refine Finset.prod_eq_one fun x hx => ?_
                have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
                have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                have hc : mult x s(a, b) = 0 := by simp [mult, hxa, hxb]
                rw [hc, pow_zero]
              rw [hca, hcb, hrest, pow_one, pow_one, mul_one]
      have hB : ∏ x ∈ B, spin s x = ∏ x : V, (spin s x) ^ (if x ∈ B then 1 else 0) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ B)]
        have h1 : ∏ x ∈ Finset.univ.filter (· ∈ B), (spin s x) ^ (if x ∈ B then 1 else 0) =
            ∏ x ∈ B, spin s x := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun x hx => by rw [ite_eq_left hx, pow_one]
        have h2 : ∏ x ∈ Finset.univ.filter (· ∉ B), (spin s x) ^ (if x ∈ B then 1 else 0) = 1 := by
          refine Finset.prod_eq_one fun x hx => by
            rw [ite_eq_right (Finset.mem_filter.mp hx).2, pow_zero]
        rw [h1, h2, mul_one]
      rw [hA, hB, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => by simp only [deg, pow_add]
    simp_rw [hprod_eq]
    rw [show (∑ s : ConfigSpace V, ∏ x : V, (spin s x) ^ (deg x)) =
        ∏ x : V, ∑ b : Bool, (if b then (1 : ℝ) else -1) ^ (deg x) from
      (Fintype.prod_sum (fun x (b : Bool) => (if b then (1 : ℝ) else -1) ^ (deg x))).symm]
    refine Finset.prod_nonneg fun x _ => ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_pow]
    rcases Nat.even_or_odd (deg x) with hev | hodd
    · rw [hev.neg_one_pow]; norm_num
    · rw [hodd.neg_one_pow]; norm_num
  rw [hZJ_expand (dobrushinField U h), hZJ_expand h]
  refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B _ => ?_
  have hJA : 0 ≤ (∏ e ∈ A, Real.sinh (J e)) * (∏ e ∈ E \ A, Real.cosh (J e)) :=
    mul_nonneg
      (Finset.prod_nonneg fun e he =>
        Real.sinh_nonneg_iff.mpr (hJ e (Finset.mem_powerset.mp hA he)))
      (Finset.prod_nonneg fun e _ => (Real.cosh_pos _).le)
  have hcosh_eq :
      (∏ x ∈ Finset.univ \ B, Real.cosh (dobrushinField U h x)) =
        ∏ x ∈ Finset.univ \ B, Real.cosh (h x) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold dobrushinField
    split
    · rfl
    · exact Real.cosh_neg (h x)
  have hsinh_le :
      (∏ x ∈ B, Real.sinh (dobrushinField U h x)) ≤ ∏ x ∈ B, Real.sinh (h x) := by
    calc
      (∏ x ∈ B, Real.sinh (dobrushinField U h x))
          ≤ |∏ x ∈ B, Real.sinh (dobrushinField U h x)| := le_abs_self _
      _ = ∏ x ∈ B, |Real.sinh (dobrushinField U h x)| := Finset.abs_prod _ _
      _ = ∏ x ∈ B, Real.sinh (h x) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            unfold dobrushinField
            have hnn : 0 ≤ Real.sinh (h x) := Real.sinh_nonneg_iff.mpr (hh x)
            split
            · exact abs_of_nonneg hnn
            · rw [Real.sinh_neg, abs_neg, abs_of_nonneg hnn]
  have hcosh_nn : 0 ≤ ∏ x ∈ Finset.univ \ B, Real.cosh (h x) :=
    Finset.prod_nonneg fun x _ => (Real.cosh_pos _).le
  rw [hcosh_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsinh_le hcosh_nn) hJA)
    (hmom_nn A B)

/-- Canonical `+`-boundary field on the 3D cubic box `CubeSite n = {0, ..., 2n}³`: each of the six
faces touched by `v` contributes `+β`. -/
def cubePlusBoundaryField (n : ℕ) (β : ℝ) (v : CubeSite n) : ℝ :=
  β * (((if v.1.1 = 0 then (1 : ℕ) else 0) + (if v.1.1 = 2 * n then 1 else 0) +
        (if v.2.1.1 = 0 then 1 else 0) + (if v.2.1.1 = 2 * n then 1 else 0) +
        (if v.2.2.1 = 0 then 1 else 0) + (if v.2.2.1 = 2 * n then 1 else 0) : ℕ) : ℝ)

lemma cubePlusBoundaryField_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (v : CubeSite n) :
    0 ≤ cubePlusBoundaryField n β v :=
  mul_nonneg hβ (Nat.cast_nonneg _)

/-- Canonical vertex bijection between `CubeSite n = (Fin (2n + 1))³` and `boxVerts 3 n`. -/
private noncomputable def cubeToBoxVerts (n : ℕ) : CubeSite n ≃ boxVerts 3 n where
  toFun v := ⟨![(v.1.1 : ℤ) - n, (v.2.1.1 : ℤ) - n, (v.2.2.1 : ℤ) - n], by
    intro i
    fin_cases i
    · change ((v.1.1 : ℤ) - n).natAbs ≤ n; have := v.1.isLt; omega
    · change ((v.2.1.1 : ℤ) - n).natAbs ≤ n; have := v.2.1.isLt; omega
    · change ((v.2.2.1 : ℤ) - n).natAbs ≤ n; have := v.2.2.isLt; omega⟩
  invFun z :=
    (⟨(z.1 0 + n).toNat, by have := z.2 0; omega⟩,
     ⟨(z.1 1 + n).toNat, by have := z.2 1; omega⟩,
     ⟨(z.1 2 + n).toNat, by have := z.2 2; omega⟩)
  left_inv v := by
    rcases v with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    exact Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  right_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i
    · have := z.2 0; dsimp; omega
    · have := z.2 1; dsimp; omega
    · have := z.2 2; dsimp; omega

private lemma cubePlusBoundaryField_eq_boxPlusField (n : ℕ) (β : ℝ) (v : CubeSite n) :
    cubePlusBoundaryField n β v = boxPlusField 3 n β (cubeToBoxVerts n v) := by
  classical
  unfold cubePlusBoundaryField boxPlusField
  congr 1
  norm_cast
  -- Both count the `ℤ³`-neighbors of `x := (cubeToBoxVerts n v).1` outside `box 3 n`
  set x : Site 3 := (cubeToBoxVerts n v).1
  have hx : x ∈ box 3 n := (cubeToBoxVerts n v).2
  -- Map `(i : Fin 3, sign : Bool)` to the outer neighbor `x + (±1) e_i`
  let Fset : Finset (Fin 3 × Bool) :=
    Finset.univ.filter fun p =>
      if p.2 then x p.1 = (n : ℤ) else x p.1 = -(n : ℤ)
  have hF_card : Fset.card =
      (if v.1.1 = 0 then 1 else 0) + (if v.1.1 = 2 * n then 1 else 0) +
      (if v.2.1.1 = 0 then 1 else 0) + (if v.2.1.1 = 2 * n then 1 else 0) +
      (if v.2.2.1 = 0 then 1 else 0) + (if v.2.2.1 = 2 * n then 1 else 0) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hx0 : x 0 = (v.1.1 : ℤ) - n := rfl
    have hx1 : x 1 = (v.2.1.1 : ℤ) - n := rfl
    have hx2 : x 2 = (v.2.2.1 : ℤ) - n := rfl
    rw [hx0, hx1, hx2]
    have h0a : ((v.1.1 : ℤ) - n = (n : ℤ)) ↔ v.1.1 = 2 * n := by omega
    have h0b : ((v.1.1 : ℤ) - n = -(n : ℤ)) ↔ v.1.1 = 0 := by omega
    have h1a : ((v.2.1.1 : ℤ) - n = (n : ℤ)) ↔ v.2.1.1 = 2 * n := by omega
    have h1b : ((v.2.1.1 : ℤ) - n = -(n : ℤ)) ↔ v.2.1.1 = 0 := by omega
    have h2a : ((v.2.2.1 : ℤ) - n = (n : ℤ)) ↔ v.2.2.1 = 2 * n := by omega
    have h2b : ((v.2.2.1 : ℤ) - n = -(n : ℤ)) ↔ v.2.2.1 = 0 := by omega
    simp only [h0a, h0b, h1a, h1b, h2a, h2b]
    omega
  simp only [Fin.ext_iff, Fin.val_zero]
  rw [← hF_card]
  -- Bijection between `Fset` and `(bondFinsetTouch 3 n \ bondFinsetInternal 3 n).filter (x ∈ ·)`
  let stepSite : Fin 3 × Bool → Site 3 := fun p =>
    x + Pi.single p.1 (if p.2 then (1 : ℤ) else -1)
  have hstep_adj : ∀ p : Fin 3 × Bool, (hypercubicLattice 3).Adj x (stepSite p) := by
    intro ⟨i, b⟩
    rw [hypercubicLattice_adj]
    rw [Finset.sum_eq_single i]
    · simp only [stepSite, Pi.add_apply, Pi.single_eq_same]
      cases b <;> simp
    · intro j _ hji
      simp [stepSite, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine Finset.card_bij (fun p _ => s(x, stepSite p)) ?_ ?_ ?_
  · intro ⟨i, b⟩ hp
    have hcond := (Finset.mem_filter.mp hp).2
    have hnotn : stepSite (i, b) ∉ box 3 n := by
      intro hin
      have hi := hin i
      simp only [stepSite, Pi.add_apply, Pi.single_eq_same] at hi
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hcond hi <;> omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, Sym2.mem_mk_left _ _⟩
    · exact (hbx_mem_bondFinsetTouch_iff 3 n x (stepSite (i, b))).mpr
        ⟨hstep_adj (i, b), Or.inl hx⟩
    · intro hin
      unfold bondFinsetInternal bondPairsInternal at hin
      obtain ⟨⟨a, c⟩, hpc, hEq⟩ := Finset.mem_image.mp hin
      have hab := (Finset.mem_filter.mp hpc).1
      rw [Finset.mem_product, mem_boxFinset, mem_boxFinset] at hab
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hnotn hab.2
      · exact hnotn hab.1
  · intro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ hEq
    rw [Sym2.eq_iff] at hEq
    have hstep_ne : ∀ p, stepSite p ≠ x := fun p => (hstep_adj p).ne.symm
    rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · dsimp only [stepSite] at h2
      have hsingle : (Pi.single i₁ (if b₁ then (1 : ℤ) else -1) : Site 3) =
          Pi.single i₂ (if b₂ then (1 : ℤ) else -1) := add_left_cancel h2
      have hi : i₁ = i₂ := by
        by_contra hne
        have h0 := congrFun hsingle i₁
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
        cases b₁ <;> simp at h0
      subst hi
      have hb : b₁ = b₂ := by
        have h0 := congrFun hsingle i₁
        simp only [Pi.single_eq_same] at h0
        cases b₁ <;> cases b₂ <;> simp at h0 ⊢
      subst hb; rfl
    · exact absurd h1.symm (hstep_ne _)
  · intro e he
    obtain ⟨hsd, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨ht, hni⟩ := Finset.mem_sdiff.mp hsd
    induction e using Sym2.inductionOn with
    | _ a c =>
      have ⟨hadj, _⟩ := (hbx_mem_bondFinsetTouch_iff 3 n a c).mp ht
      have hpair : ∃ y : Site 3, s(a, c) = s(x, y) ∧ (hypercubicLattice 3).Adj x y ∧
          y ∉ box 3 n := by
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · refine ⟨c, rfl, hadj, fun hc => hni ?_⟩
          unfold bondFinsetInternal bondPairsInternal
          exact Finset.mem_image.mpr ⟨(x, c), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨mem_boxFinset.mpr hx, mem_boxFinset.mpr hc⟩, hadj⟩, rfl⟩
        · refine ⟨a, Sym2.eq_swap, hadj.symm, fun ha => hni ?_⟩
          unfold bondFinsetInternal bondPairsInternal
          exact Finset.mem_image.mpr ⟨(a, x), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨mem_boxFinset.mpr ha, mem_boxFinset.mpr hx⟩, hadj⟩, rfl⟩
      obtain ⟨y, heq, hadj_xy, hyn⟩ := hpair
      rw [hypercubicLattice_adj] at hadj_xy
      have hex_i : ∃ i : Fin 3, (x i - y i).natAbs = 1 ∧
          ∀ j : Fin 3, j ≠ i → x j = y j := by
        have hpos : ∃ i : Fin 3, 0 < (x i - y i).natAbs := by
          by_contra h
          push Not at h
          have h0 : ∑ j : Fin 3, (x j - y j).natAbs = 0 :=
            Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h j)
          omega
        obtain ⟨i, hi⟩ := hpos
        have hi1 : (x i - y i).natAbs = 1 := by
          have hle : (x i - y i).natAbs ≤ ∑ j : Fin 3, (x j - y j).natAbs :=
            Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        refine ⟨i, hi1, fun j hji => ?_⟩
        have hle2 : (x i - y i).natAbs + (x j - y j).natAbs ≤
            ∑ k : Fin 3, (x k - y k).natAbs := by
          rw [← Finset.sum_pair (f := fun k : Fin 3 => (x k - y k).natAbs) hji.symm]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
        have hj0 : (x j - y j).natAbs = 0 := by omega
        exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hj0)
      obtain ⟨i, hi1, hj0⟩ := hex_i
      have hdiff : y i - x i = 1 ∨ y i - x i = -1 := by omega
      have hy_gt : n < (y i).natAbs := by
        by_contra hle
        apply hyn
        intro j
        by_cases hji : j = i
        · subst hji; omega
        · rw [← hj0 j hji]; exact hx j
      rcases hdiff with hp | hm
      · refine ⟨(i, true), ?_, ?_⟩
        · simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
          have hxi := hx i
          omega
        · rw [heq]; congr 1
          funext j
          by_cases hji : j = i
          · subst hji; simp only [stepSite, Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
          · simp only [stepSite, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
            exact hj0 j hji
      · refine ⟨(i, false), ?_, ?_⟩
        · simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte]
          have hxi := hx i
          omega
        · rw [heq]; congr 1
          funext j
          by_cases hji : j = i
          · subst hji
            simp only [stepSite, Pi.add_apply, Pi.single_eq_same, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [stepSite, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
            exact hj0 j hji

/-- Interior `+` magnetization bound on `CubeSite n`: every interior site at distance `≥ r` from
all six faces of `[-n, n]³` has `+` magnetization bounded above by `fvMagnetization 3 β r`. -/
lemma cube_interior_spin_le_fvMagnetization (n r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {v : CubeSite n} (hv : isInteriorSite n r v) :
    expJ (cubeEdges n) (fun _ => β) (cubePlusBoundaryField n β) (fun s => spin s v) ≤
      fvMagnetization 3 β r := by
  classical
  let eV := cubeToBoxVerts n
  let eCfg : ConfigSpace (CubeSite n) ≃ ConfigSpace (boxVerts 3 n) :=
    Equiv.arrowCongr eV (Equiv.refl Bool)
  have hE_map : (cubeEdges n).image (Sym2.map eV) = (boxGraph 3 n).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_image, boxGraph, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨eb, heb, hEq⟩
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp heb
        have hadj := (Finset.mem_filter.mp hpq).2
        simp only [cubeAdj, decide_eq_true_eq] at hadj
        have hlat : (hypercubicLattice 3).Adj (eV p).1 (eV q).1 := by
          rw [hypercubicLattice_adj, Fin.sum_univ_three]
          change (((p.1.1 : ℤ) - n) - ((q.1.1 : ℤ) - n)).natAbs +
            (((p.2.1.1 : ℤ) - n) - ((q.2.1.1 : ℤ) - n)).natAbs +
            (((p.2.2.1 : ℤ) - n) - ((q.2.2.1 : ℤ) - n)).natAbs = 1
          have h0 : ((p.1.1 : ℤ) - n) - ((q.1.1 : ℤ) - n) = (p.1.1 : ℤ) - (q.1.1 : ℤ) := by ring
          have h1 : ((p.2.1.1 : ℤ) - n) - ((q.2.1.1 : ℤ) - n) =
              (p.2.1.1 : ℤ) - (q.2.1.1 : ℤ) := by ring
          have h2 : ((p.2.2.1 : ℤ) - n) - ((q.2.2.1 : ℤ) - n) =
              (p.2.2.1 : ℤ) - (q.2.2.1 : ℤ) := by ring
          rw [h0, h1, h2]
          exact hadj
        rw [Sym2.map_mk, Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hlat
        · rw [← h1, ← h2]; exact hlat.symm
      · intro hadj
        refine ⟨s(eV.symm a, eV.symm b), ?_, by simp⟩
        refine Finset.mem_image.mpr ⟨(eV.symm a, eV.symm b),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            ?_⟩, rfl⟩
        simp only [cubeAdj, decide_eq_true_eq]
        rw [hypercubicLattice_adj, Fin.sum_univ_three] at hadj
        have ha0 := a.2 0; have ha1 := a.2 1; have ha2 := a.2 2
        have hb0 := b.2 0; have hb1 := b.2 1; have hb2 := b.2 2
        dsimp only [eV, cubeToBoxVerts, Equiv.coe_fn_symm_mk]
        have h0 : (((a.1 0 + n).toNat : ℤ) - ((b.1 0 + n).toNat : ℤ)).natAbs =
            (a.1 0 - b.1 0).natAbs := by congr 1; omega
        have h1 : (((a.1 1 + n).toNat : ℤ) - ((b.1 1 + n).toNat : ℤ)).natAbs =
            (a.1 1 - b.1 1).natAbs := by congr 1; omega
        have h2 : (((a.1 2 + n).toNat : ℤ) - ((b.1 2 + n).toNat : ℤ)).natAbs =
            (a.1 2 - b.1 2).natAbs := by congr 1; omega
        rw [h0, h1, h2]
        exact hadj
  have htr : expJ (cubeEdges n) (fun _ => β) (cubePlusBoundaryField n β) (fun s => spin s v) =
      expJ (boxGraph 3 n).edgeFinset (fun _ => β) (boxPlusField 3 n β)
        (fun s => spin s (eV v)) := by
    have hwJ_eq : ∀ s : ConfigSpace (CubeSite n),
        wJ (boxGraph 3 n).edgeFinset (fun _ => β) (boxPlusField 3 n β) (eCfg s) =
          wJ (cubeEdges n) (fun _ => β) (cubePlusBoundaryField n β) s := by
      intro s
      unfold wJ
      congr 1; congr 1
      · rw [← hE_map, Finset.sum_image (Sym2.map.injective eV.injective).injOn]
        refine Finset.sum_congr rfl fun eb _ => ?_
        induction eb using Sym2.inductionOn with
        | _ p q =>
          simp only [Sym2.map_mk, bond_mk, spin, eCfg, Equiv.arrowCongr_apply,
            Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
      · rw [← eV.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← cubePlusBoundaryField_eq_boxPlusField n β p]
        simp only [spin, eCfg, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          Equiv.symm_apply_apply]
    unfold expJ ZJ
    rw [← eCfg.sum_comp, ← eCfg.sum_comp]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hwJ_eq s]
      simp only [spin, eCfg, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
        Equiv.symm_apply_apply]
    · exact Finset.sum_congr rfl fun s _ => (hwJ_eq s).symm
  rw [htr, ← integral_plusMeasure_spin_eq_expJ 3 n β (eV v).2]
  have hsub : ∀ z ∈ box 3 r, (eV v).1 + z ∈ box 3 n := by
    intro z hz i
    obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := hv
    fin_cases i
    · have hz0 := hz 0; change (((v.1.1 : ℤ) - n) + z 0).natAbs ≤ n; omega
    · have hz1' := hz 1; change (((v.2.1.1 : ℤ) - n) + z 1).natAbs ≤ n; omega
    · have hz2' := hz 2; change (((v.2.2.1 : ℤ) - n) + z 2).natAbs ≤ n; omega
  exact (plusMeasure_spin_le_fvMagnetization 3 n r hβ hsub).2

/-- **Unconditional 3D Cubic Critical Ising Surface Tension Vanishing Theorem:**
at `β_c(3)`, the 3D cubic Dobrushin interface free-energy density
`(log Z^+_n - log Z^{±}_n) / (2n + 1)²` converges unconditionally to `0` as `n → ∞`. -/
theorem cubic_ising_critical_surface_tension_eq_zero :
    Tendsto (fun n =>
      (Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
          (cubePlusBoundaryField n (Ising.betaC 3))) -
        Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
          (dobrushinField (upperHalf n) (cubePlusBoundaryField n (Ising.betaC 3))))) /
        (((2 * n + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hβ : 0 < Ising.betaC 3 := ising_betaC_pos_of_two_le (by norm_num)
  have hfv0 : Tendsto (fvMagnetization 3 (Ising.betaC 3)) atTop (𝓝 0) := by
    rw [← ising_magnetization_betaC_three_eq_zero]
    exact fvMagnetization_tendsto_magnetization 3 (by norm_num) hβ
  have hfv_nn : ∀ r, 0 ≤ fvMagnetization 3 (Ising.betaC 3) r := fun r => by
    have hsub : ∀ z ∈ box 3 r, Ising.origin 3 + z ∈ box 3 r := fun z hz => by
      simpa [Ising.origin] using hz
    exact (plusMeasure_spin_le_fvMagnetization 3 r r hβ.le hsub).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgap_ev : ∀ᶠ r in atTop, fvMagnetization 3 (Ising.betaC 3) r < ε / (8 * Ising.betaC 3) :=
    hfv0.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨r, hr⟩ := hgap_ev.exists
  have hdenom : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n : ℕ => by exact_mod_cast (by omega : n ≤ 2 * n + 1))
      tendsto_natCast_atTop_atTop
  have hcollar : Tendsto (fun n : ℕ =>
      2 * Ising.betaC 3 * ((8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hdenom).const_mul (2 * Ising.betaC 3)
  have hcol_ev : ∀ᶠ n in atTop,
      2 * Ising.betaC 3 * ((8 * (r : ℝ)) / ((2 * n + 1 : ℕ) : ℝ)) < ε / 2 :=
    hcollar.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hcol_ev
  refine ⟨max N₁ (r + 1), fun n hn => ?_⟩
  have hnn : 0 ≤ (Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
        (cubePlusBoundaryField n (Ising.betaC 3))) -
      Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
        (dobrushinField (upperHalf n) (cubePlusBoundaryField n (Ising.betaC 3))))) /
      (((2 * n + 1) ^ 2 : ℕ) : ℝ) := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [sub_nonneg]
    exact Real.log_le_log (ZJ_pos _ _ _)
      (ZJ_dobrushinField_le (cubeEdges n) (fun _ => Ising.betaC 3) (fun _ _ => hβ.le)
        (upperHalf n) (cubePlusBoundaryField n (Ising.betaC 3))
        (cubePlusBoundaryField_nonneg n hβ.le))
  have hup := cubic_ising_interface_density_le_gap_add_collar
    (n := n) (r := r) (le_trans (le_max_right _ _) hn) hβ.le
    (cubePlusBoundaryField n (Ising.betaC 3)) (cubePlusBoundaryField_nonneg n hβ.le)
    (fvMagnetization 3 (Ising.betaC 3) r) (hfv_nn r)
    (fun v hv => cube_interior_spin_le_fvMagnetization n r hβ.le hv)
  have h4β : 4 * Ising.betaC 3 * fvMagnetization 3 (Ising.betaC 3) r < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hr (by positivity : (0 : ℝ) < 4 * Ising.betaC 3)
    have hsimp : 4 * Ising.betaC 3 * (ε / (8 * Ising.betaC 3)) = ε / 2 := by
      field_simp [hβ.ne']; ring
    linarith
  have hcol := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end SubboxAndSurfaceTension

end Criticality
end Ising
end StatMech
