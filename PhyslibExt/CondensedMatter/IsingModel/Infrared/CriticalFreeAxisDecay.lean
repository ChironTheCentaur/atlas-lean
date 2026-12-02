/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.TorusSparseGreenDecay
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.TorusEmbedding
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalSimonMass
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingState
public import PhyslibExt.CondensedMatter.IsingModel.FiniteVolumeDomain
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.CorrelationMonotone
public import PhyslibExt.CondensedMatter.IsingModel.Peierls

/-!
# CriticalFreeAxisDecay

## i. Overview

Unconditional decay along every coordinate axis of the infinite-volume free-boundary Ising
two-point function at the critical inverse temperature `β_c(d)` in every dimension `d ≥ 3`
(in particular for the 3D cubic Ising model `d = 3`):

$$\forall d \ge 3,\ \forall i : \mathrm{Fin}\ d,\quad
  \lim_{r \to \infty} \langle \sigma_0 \sigma_{-r e_i} \rangle^{\mathrm{free}}_{\beta_c(d)} = 0.$$

The proof combines:
1. Finite-volume Griffiths II monotonicity under box enlargement and monotone convergence of
   finite-volume free correlations `freeBoxTwoPoint d n β x y` to the infinite-volume free state
   `freeTwoPoint d β x y`;
2. Left-continuity of `β ↦ freeTwoPoint d β x y` at every `β₀ > 0`
   (`freeTwoPoint_tendsto_fromBelow`) as a supremum of continuous increasing functions;
3. Subcritical infrared domination via torus embedding (`freeCorr_le_isingTorusTwoPoint`),
   Messager–Miracle-Solé axis monotonicity (`isingTorusTwoPoint_axis_antitone`), sparse-block
   Gaussian domination (`isingTorusTwoPoint_sparseAxisEndpoint_le_greenBlockAverage`), uniform
   sparse-block Green decay (`isingTorusSparseGreenAverage_eventually_le`), and subcritical
   zero-mode vanishing (`isingTorusZeroMode_eventually_small_subcritical`).

This establishes the complete infrared half of the Aizenman–Duminil-Copin–Sidoravicius (2015)
continuity theorem in `d ≥ 3`.

## ii. References

- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and
  continuous symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the
  Ising ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity
  of Ising model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators

namespace StatMech.Ising.Infrared

open StatMech.Ising StatMech.Lattice StatMech.Percolation StatMech.Sharpness

/-! ## A. Monotonicity and infinite-volume convergence of free-boundary spin products -/

section FreeBoxLimit

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isingExpectation_spinProd_mono_graph
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (beta h : ℝ) (hbeta : 0 ≤ beta) (hh : 0 ≤ h) (hGH : G ≤ H)
    (A : Finset V) :
    isingExpectation G beta h (spinProd A) ≤
      isingExpectation H beta h (spinProd A) := by
  rw [isingExpectation_spinProd_eq_expJ G,
    isingExpectation_spinProd_eq_expJ H]
  apply griffiths_mono G.edgeFinset H.edgeFinset
    (fun _ ↦ beta) (fun _ ↦ beta * h)
  · exact SimpleGraph.edgeFinset_mono hGH
  · exact fun _ _ ↦ hbeta
  · exact fun _ ↦ mul_nonneg hbeta hh
  · exact fun e he _ ↦ H.not_isDiag_of_mem_edgeFinset he

theorem isingExpectation_spinProd_induce_le
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (P : V → Prop) [DecidablePred P]
    (beta h : ℝ) (hbeta : 0 ≤ beta) (hh : 0 ≤ h)
    (A : Finset {u // P u}) :
    isingExpectation (K.comap (Subtype.val : {u // P u} → V)) beta h
        (spinProd A) ≤
      isingExpectation K beta h
        (spinProd (A.map (Function.Embedding.subtype P))) := by
  let L : SimpleGraph {u // P u} := StatMech.FK.agl_left K P
  let R : SimpleGraph {u // ¬ P u} := StatMech.FK.agl_right K P
  let I : SimpleGraph {u // ¬ P u} := ⊥
  let S : SimpleGraph ({u // P u} ⊕ {u // ¬ P u}) := L ⊕g I
  let T : SimpleGraph ({u // P u} ⊕ {u // ¬ P u}) :=
    StatMech.FK.agl_glueGraph K P
  have hSI : S ≤ L ⊕g R := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · change L.Adj a b at hab ⊢
      exact hab
    · exfalso
      simp only [S, SimpleGraph.sum_adj] at hab
    · exfalso
      simp only [S, SimpleGraph.sum_adj] at hab
    · exfalso
      simp only [S, I, SimpleGraph.sum_adj, SimpleGraph.bot_adj] at hab
  have hST : S ≤ T :=
    le_trans hSI (show L ⊕g R ≤ T from
      (StatMech.FK.agl_partitionCrossInterface K P).le)
  have hmap :
      (A.map ⟨Sum.inl, Sum.inl_injective⟩).map
          (StatMech.FK.agl_sumEquiv P).toEmbedding =
        A.map (Function.Embedding.subtype P) := by
    rw [Finset.map_map]
    apply congrArg (fun e : {u // P u} ↪ V ↦ A.map e)
    ext x
    rfl
  calc
    isingExpectation (K.comap (Subtype.val : {u // P u} → V)) beta h
        (spinProd A) =
        isingExpectation S beta h
          (spinProd (A.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
      symm
      exact isingExpectation_spinProd_sum_inl L I beta h A
    _ ≤ isingExpectation T beta h
          (spinProd (A.map ⟨Sum.inl, Sum.inl_injective⟩)) :=
      isingExpectation_spinProd_mono_graph S T beta h hbeta hh hST _
    _ = isingExpectation K beta h
          (spinProd (A.map (Function.Embedding.subtype P))) := by
      rw [isingExpectation_spinProd_relabel T K
        (StatMech.FK.agl_sumEquiv P)
        (StatMech.FK.agl_glueGraph_adj K P) beta h
        (A.map ⟨Sum.inl, Sum.inl_injective⟩)]
      rw [hmap]

omit [Fintype V] [DecidableEq V] in
private lemma spinProd_le_one_aux (A : Finset V) (s : ConfigSpace V) :
    spinProd A s ≤ 1 := by
  have habs : |spinProd A s| = 1 := by
    unfold spinProd
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro x _
    unfold spin
    cases s x <;> norm_num
  exact (le_abs_self _).trans habs.le

theorem isingExpectation_spinProd_le_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (beta h : ℝ) (A : Finset V) :
    isingExpectation G beta h (spinProd A) ≤ 1 := by
  unfold isingExpectation
  calc
    (∑ s : ConfigSpace V, isingProb G beta h s * spinProd A s) ≤
        ∑ s : ConfigSpace V, isingProb G beta h s * 1 := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (spinProd_le_one_aux A s)
        (isingProb_nonneg G beta h s)
    _ = 1 := by simp [isingProb_sum_eq_one]

/-- The subset of `sctBox d n` corresponding to a finite site set `A ⊆ box d n`. -/
noncomputable def boxSpinSupport (d n : ℕ) (A : Finset (Site d)) :
    Finset (sctBox d n) :=
  Finset.univ.filter fun x ↦ x.1 ∈ A

theorem spinProd_glue_eq_boxSpinSupport
    (d n : ℕ) (A : Finset (Site d))
    (hA : ↑A ⊆ box d n) (tau : ConfigSpace (sctBox d n)) :
    spinProd A (glue (minusField d) tau) =
      spinProd (boxSpinSupport d n A) tau := by
  have hsupp : (boxSpinSupport d n A).image Subtype.val = A := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa [boxSpinSupport] using hy
    · intro hx
      rw [Finset.mem_image]
      let y : sctBox d n := ⟨x, hA hx⟩
      exact ⟨y, by simp [boxSpinSupport, y, hx], rfl⟩
  unfold spinProd
  calc
    (∏ x ∈ A, spin (glue (minusField d) tau) x) =
        ∏ x ∈ (boxSpinSupport d n A).image Subtype.val,
          spin (glue (minusField d) tau) x := by rw [hsupp]
    _ = ∏ x ∈ boxSpinSupport d n A,
          spin (glue (minusField d) tau) x.1 := by
      rw [Finset.prod_image Subtype.val_injective.injOn]
    _ = ∏ x ∈ boxSpinSupport d n A, spin tau x := by
      apply Finset.prod_congr rfl
      intro x _
      simp [spin, glue, x.2]

theorem integral_freeMeasure_spinProd
    (d n : ℕ) (beta h : ℝ) (A : Finset (Site d))
    (hA : ↑A ⊆ box d n) :
    ∫ omega, spinProd A omega
        ∂(freeMeasure d n beta h : Measure (ConfigSpace (Site d))) =
      isingExpectation (sctBoxGraph d n) beta h
        (spinProd (boxSpinSupport d n A)) := by
  change (∫ omega, spinProd A omega
    ∂(fvMeasure (minusField d) n (bondFinsetInternal d n) beta h)) = _
  rw [integral_fvMeasure_eq_sum]
  unfold isingExpectation
  apply Finset.sum_congr rfl
  intro tau _
  rw [sct_fvProb_eq_isingProb]
  congr 1
  exact spinProd_glue_eq_boxSpinSupport d n A hA tau

theorem boxSpinSupport_map_inclusion
    (d : ℕ) {n m : ℕ} (hnm : n ≤ m) (A : Finset (Site d))
    (hA : ↑A ⊆ box d n) :
    ((boxSpinSupport d n A).map
        (sctBoxInclusionEquiv d hnm).toEmbedding).map
        (Function.Embedding.subtype (sctBoxInLarger d n m)) =
      boxSpinSupport d m A := by
  ext z
  simp only [Finset.mem_map, boxSpinSupport, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact hx
  · intro hz
    let x : sctBox d n := ⟨z.1, hA hz⟩
    let w : {z : sctBox d m // sctBoxInLarger d n m z} :=
      sctBoxInclusionEquiv d hnm x
    refine ⟨w, ⟨x, ?_, rfl⟩, ?_⟩
    · exact hz
    · apply Subtype.ext
      rfl

theorem isingExpectation_boxSpinSupport_mono
    (d : ℕ) {n m : ℕ} (hnm : n ≤ m) (beta : ℝ) (hbeta : 0 ≤ beta)
    (A : Finset (Site d)) (hA : ↑A ⊆ box d n) :
    isingExpectation (sctBoxGraph d n) beta 0
        (spinProd (boxSpinSupport d n A)) ≤
      isingExpectation (sctBoxGraph d m) beta 0
        (spinProd (boxSpinSupport d m A)) := by
  let e := sctBoxInclusionEquiv d hnm
  calc
    isingExpectation (sctBoxGraph d n) beta 0
        (spinProd (boxSpinSupport d n A)) =
        isingExpectation
          ((sctBoxGraph d m).comap
            (Subtype.val :
              {z : sctBox d m // sctBoxInLarger d n m z} → sctBox d m)) beta 0
          (spinProd ((boxSpinSupport d n A).map e.toEmbedding)) := by
      exact isingExpectation_spinProd_relabel (sctBoxGraph d n)
        ((sctBoxGraph d m).comap
          (Subtype.val :
            {z : sctBox d m // sctBoxInLarger d n m z} → sctBox d m))
        e (sctBoxInclusionEquiv_adj d hnm) beta 0 (boxSpinSupport d n A)
    _ ≤ isingExpectation (sctBoxGraph d m) beta 0
          (spinProd (((boxSpinSupport d n A).map e.toEmbedding).map
            (Function.Embedding.subtype (sctBoxInLarger d n m)))) :=
      isingExpectation_spinProd_induce_le (sctBoxGraph d m)
        (sctBoxInLarger d n m) beta 0 hbeta (le_refl 0) _
    _ = isingExpectation (sctBoxGraph d m) beta 0
          (spinProd (boxSpinSupport d m A)) := by
      rw [boxSpinSupport_map_inclusion d hnm A hA]

theorem continuous_spinProd {d : ℕ} (A : Finset (Site d)) :
    Continuous (spinProd A : ConfigSpace (Site d) → ℝ) := by
  classical
  induction A using Finset.induction with
  | empty =>
      rw [show (spinProd (∅ : Finset (Site d)) : ConfigSpace (Site d) → ℝ) = fun _ => 1 from
        funext fun _ => by simp [spinProd]]
      exact continuous_const
  | @insert x A hx ih =>
      rw [show spinProd (insert x A) =
          fun omega => spin omega x * spinProd A omega by
        funext omega
        simp [spinProd, hx]]
      exact (continuous_spin_apply x).mul ih

/-- `spinProd A` packaged as a `BoundedContinuousFunction` on `ConfigSpace (Site d)`. -/
noncomputable def spinProdBCF (d : ℕ) (A : Finset (Site d)) :
    BoundedContinuousFunction (ConfigSpace (Site d)) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨spinProd A, continuous_spinProd A⟩

@[simp] theorem spinProdBCF_apply (d : ℕ) (A : Finset (Site d))
    (omega : ConfigSpace (Site d)) :
    spinProdBCF d A omega = spinProd A omega := rfl

theorem integral_freeMeasure_spinProd_tendsto_freeState
    (d : ℕ) (beta : ℝ) (hbeta : 0 ≤ beta) (A : Finset (Site d)) :
    Tendsto
      (fun n => ∫ omega, spinProd A omega
        ∂(freeMeasure d n beta 0 : Measure (ConfigSpace (Site d))))
      atTop
      (nhds (∫ omega, spinProd A omega
        ∂(freeState d beta 0 : Measure (ConfigSpace (Site d))))) := by
  let a : ℕ → ℝ := fun n =>
    ∫ omega, spinProd A omega
      ∂(freeMeasure d n beta 0 : Measure (ConfigSpace (Site d)))
  obtain ⟨N, hAN⟩ := finite_subset_box (↑A : Set (Site d)) A.finite_toSet
  have hA_add (k : ℕ) : ↑A ⊆ box d (k + N) :=
    hAN.trans (box_mono d (Nat.le_add_left N k))
  have htail_mono : Monotone (fun k => a (k + N)) := by
    intro k l hkl
    change a (k + N) ≤ a (l + N)
    rw [show a (k + N) = isingExpectation (sctBoxGraph d (k + N)) beta 0
        (spinProd (boxSpinSupport d (k + N) A)) by
      exact integral_freeMeasure_spinProd d (k + N) beta 0 A (hA_add k)]
    rw [show a (l + N) = isingExpectation (sctBoxGraph d (l + N)) beta 0
        (spinProd (boxSpinSupport d (l + N) A)) by
      exact integral_freeMeasure_spinProd d (l + N) beta 0 A (hA_add l)]
    exact isingExpectation_boxSpinSupport_mono d (Nat.add_le_add_right hkl N)
      beta hbeta A (hA_add k)
  have htail_bdd : BddAbove (Set.range (fun k => a (k + N))) := by
    refine ⟨1, ?_⟩
    rintro y ⟨k, rfl⟩
    change a (k + N) ≤ 1
    rw [show a (k + N) = isingExpectation (sctBoxGraph d (k + N)) beta 0
        (spinProd (boxSpinSupport d (k + N) A)) by
      exact integral_freeMeasure_spinProd d (k + N) beta 0 A (hA_add k)]
    exact isingExpectation_spinProd_le_one (sctBoxGraph d (k + N)) beta 0 _
  let L : ℝ := ⨆ k, a (k + N)
  have htail : Tendsto (fun k => a (k + N)) atTop (nhds L) := by
    simpa only [L] using tendsto_atTop_ciSup htail_mono htail_bdd
  have hfull : Tendsto a atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat N).1 htail
  obtain ⟨phi, hphi, hweak⟩ := freeState_isInfiniteVolumeState d beta 0
  have hsub_free := hweak.tendsto_integral (spinProdBCF d A)
  have hsub_L : Tendsto (fun k => a (phi k)) atTop (nhds L) :=
    hfull.comp hphi.tendsto_atTop
  have hsub_free' : Tendsto (fun k => a (phi k)) atTop
      (nhds (∫ omega, spinProd A omega
        ∂(freeState d beta 0 : Measure (ConfigSpace (Site d))))) := by
    simpa only [a, Function.comp_apply, spinProdBCF_apply] using hsub_free
  have hL : L = ∫ omega, spinProd A omega
      ∂(freeState d beta 0 : Measure (ConfigSpace (Site d))) :=
    tendsto_nhds_unique hsub_L hsub_free'
  simpa only [a, hL] using hfull

end FreeBoxLimit

/-! ## B. Left-continuity of the infinite-volume free two-point function -/

section FreeLeftContinuous

variable {d : ℕ}

/-- The finite-volume free-boundary two-point correlation `⟨σ_x σ_y⟩^{free}_{B(n), β, 0}`. -/
noncomputable def freeBoxTwoPoint (d n : ℕ) (beta : ℝ) (x y : Site d) : ℝ :=
  ∫ omega, spinProd ({x, y} : Finset (Site d)) omega
    ∂(freeMeasure d n beta 0 : Measure (ConfigSpace (Site d)))

/-- The infinite-volume free-boundary two-point correlation `⟨σ_x σ_y⟩^{free}_{β, 0}`. -/
noncomputable def freeTwoPoint (d : ℕ) (beta : ℝ) (x y : Site d) : ℝ :=
  ∫ omega, spinProd ({x, y} : Finset (Site d)) omega
    ∂(freeState d beta 0 : Measure (ConfigSpace (Site d)))

theorem continuous_freeBoxTwoPoint
    (n : ℕ) (x y : Site d)
    (hxy : ({x, y} : Finset (Site d)) ⊆ Ising.boxFinset d n) :
    Continuous (fun beta => freeBoxTwoPoint d n beta x y) := by
  have heq : (fun beta => freeBoxTwoPoint d n beta x y) =
      fun beta => isingExpectation (sctBoxGraph d n) beta 0
        (spinProd (boxSpinSupport d n ({x, y} : Finset (Site d)))) := by
    funext beta
    unfold freeBoxTwoPoint
    rw [integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d))]
    intro z hz
    exact Ising.mem_boxFinset.mp (hxy hz)
  rw [heq, continuous_iff_continuousAt]
  intro beta
  exact (IsingFK.corr_hasDerivAt (sctBoxGraph d n) 0 beta
    (boxSpinSupport d n ({x, y} : Finset (Site d)))).continuousAt

theorem freeBoxTwoPoint_mono_beta
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbg : beta ≤ gamma)
    (n : ℕ) (x y : Site d)
    (hxy : ({x, y} : Finset (Site d)) ⊆ Ising.boxFinset d n) :
    freeBoxTwoPoint d n beta x y ≤ freeBoxTwoPoint d n gamma x y := by
  unfold freeBoxTwoPoint
  rw [integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d)),
    integral_freeMeasure_spinProd d n gamma 0 ({x, y} : Finset (Site d))]
  · exact IsingFK.corr_monotone (sctBoxGraph d n) 0 le_rfl
      (boxSpinSupport d n ({x, y} : Finset (Site d)))
      hbeta (le_trans hbeta hbg) hbg
  · intro z hz
    exact Ising.mem_boxFinset.mp (hxy hz)
  · intro z hz
    exact Ising.mem_boxFinset.mp (hxy hz)

theorem freeBoxTwoPoint_le_freeTwoPoint
    (beta : ℝ) (hbeta : 0 ≤ beta)
    (n : ℕ) (x y : Site d)
    (hxy : ({x, y} : Finset (Site d)) ⊆ Ising.boxFinset d n) :
    freeBoxTwoPoint d n beta x y ≤ freeTwoPoint d beta x y := by
  let A : Finset (Site d) := {x, y}
  let f : ℕ → ℝ := fun m => freeBoxTwoPoint d m beta x y
  have hlim : Tendsto f atTop (nhds (freeTwoPoint d beta x y)) := by
    simpa [f, A, freeBoxTwoPoint, freeTwoPoint] using
      (integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta A)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hnm
  unfold f freeBoxTwoPoint
  rw [integral_freeMeasure_spinProd d n beta 0 A,
    integral_freeMeasure_spinProd d m beta 0 A]
  · exact isingExpectation_boxSpinSupport_mono d hnm beta hbeta A
      (fun z hz => Ising.mem_boxFinset.mp (hxy hz))
  · intro z hz
    exact box_mono d hnm (Ising.mem_boxFinset.mp (hxy hz))
  · intro z hz
    exact Ising.mem_boxFinset.mp (hxy hz)

theorem freeTwoPoint_mono_beta
    {beta gamma : ℝ} (hbeta : 0 ≤ beta) (hbg : beta ≤ gamma)
    (x y : Site d) :
    freeTwoPoint d beta x y ≤ freeTwoPoint d gamma x y := by
  let A : Finset (Site d) := {x, y}
  obtain ⟨N, hAN⟩ := Lattice.finite_subset_box
    (↑A : Set (Site d)) A.finite_toSet
  have hlimBeta := integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta A
  have hlimGamma := integral_freeMeasure_spinProd_tendsto_freeState
    d gamma (le_trans hbeta hbg) A
  apply le_of_tendsto_of_tendsto hlimBeta hlimGamma
  filter_upwards [eventually_ge_atTop N] with n hn
  apply freeBoxTwoPoint_mono_beta hbeta hbg n x y
  intro z hz
  rw [Ising.mem_boxFinset]
  exact box_mono d hn (hAN hz)

/-- Left-continuity of the infinite-volume free two-point function at every `β₀ > 0`. -/
theorem freeTwoPoint_tendsto_fromBelow
    (beta0 : ℝ) (hbeta0 : 0 < beta0) (x y : Site d) :
    Tendsto
      (fun n : ℕ => freeTwoPoint d (beta0 - 1 / (n + 1 : ℝ)) x y)
      atTop (nhds (freeTwoPoint d beta0 x y)) := by
  let b : ℕ → ℝ := fun n => beta0 - 1 / (n + 1 : ℝ)
  let L := freeTwoPoint d beta0 x y
  have hb : Tendsto b atTop (nhds beta0) := by
    simpa [b] using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0)))
  rw [tendsto_order]
  constructor
  · intro a ha
    let A : Finset (Site d) := {x, y}
    have hvol := integral_freeMeasure_spinProd_tendsto_freeState d beta0 hbeta0.le A
    have halow : ∀ᶠ n in atTop, a < freeBoxTwoPoint d n beta0 x y := by
      simpa [freeBoxTwoPoint, freeTwoPoint, L, A] using
        (tendsto_order.mp hvol).1 a ha
    obtain ⟨N, hAN⟩ := Lattice.finite_subset_box (↑A : Set (Site d)) A.finite_toSet
    obtain ⟨n, hnN, han⟩ : ∃ n ≥ N, a < freeBoxTwoPoint d n beta0 x y := by
      have hevent := halow.and (eventually_ge_atTop N)
      obtain ⟨n, han, hnN⟩ := hevent.exists
      exact ⟨n, hnN, han⟩
    have hAn : A ⊆ Ising.boxFinset d n := by
      intro z hz
      rw [Ising.mem_boxFinset]
      exact box_mono d hnN (hAN hz)
    have hfiniteBase := (continuous_freeBoxTwoPoint n x y hAn).tendsto beta0
    have hfinite : Tendsto (fun m => freeBoxTwoPoint d n (b m) x y)
        atTop (nhds (freeBoxTwoPoint d n beta0 x y)) :=
      hfiniteBase.comp hb
    have hbelow : ∀ᶠ m in atTop, a < freeBoxTwoPoint d n (b m) x y :=
      (tendsto_order.mp hfinite).1 a han
    have hbpos : ∀ᶠ m in atTop, 0 ≤ b m := by
      filter_upwards [(tendsto_order.mp hb).1 0 hbeta0] with m hm
      exact hm.le
    filter_upwards [hbelow, hbpos] with m ham hbm
    exact ham.trans_le (freeBoxTwoPoint_le_freeTwoPoint (b m) hbm n x y hAn)
  · intro a ha
    have hbpos : ∀ᶠ n in atTop, 0 ≤ b n := by
      filter_upwards [(tendsto_order.mp hb).1 0 hbeta0] with n hn
      exact hn.le
    have hble : ∀ n, b n ≤ beta0 := by
      intro n
      dsimp [b]
      have : 0 ≤ (1 / (n + 1 : ℝ)) := by positivity
      linarith
    filter_upwards [hbpos] with n hbn
    exact (freeTwoPoint_mono_beta hbn (hble n) x y).trans_lt ha

end FreeLeftContinuous

/-! ## C. Critical free-state axis correlation vanishing in all dimensions `d ≥ 3` -/

section CriticalAxisDecay

variable {d : ℕ}

private noncomputable def boxFinsetEquiv (d n : ℕ) :
    sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

private theorem boxFinsetEquiv_adj (d n : ℕ) (x y : sctBox d n) :
    (sctBoxGraph d n).Adj x y ↔
      (graphS d (Ising.boxFinset d n)).Adj
        (boxFinsetEquiv d n x) (boxFinsetEquiv d n y) := by
  rfl

set_option maxHeartbeats 800000 in
-- Graph relabeling and Finset support unfolding on finite box graphs require extra heartbeats.
private theorem freeBoxTwoPoint_eq_freeCorr
    (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩
        ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let a : sctBox d n := ⟨x, hx⟩
  let b : sctBox d n := ⟨y, hy⟩
  let _ : Fintype {z // z ∈ Ising.boxFinset d n} :=
    Finset.Subtype.fintype (Ising.boxFinset d n)
  rw [freeBoxTwoPoint,
    integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d))]
  · have hrel := Ising.isingExpectation_spinProd_relabel
      (sctBoxGraph d n) (graphS d (Ising.boxFinset d n))
      (boxFinsetEquiv d n) (boxFinsetEquiv_adj d n) beta 0
      ({a, b} : Finset (sctBox d n))
    have hsupp : boxSpinSupport d n ({x, y} : Finset (Site d)) =
        ({a, b} : Finset (sctBox d n)) := by
      ext z
      simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact Or.inl (Subtype.ext hz)
        · exact Or.inr (Subtype.ext hz)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hmap : ({a, b} : Finset (sctBox d n)).map
        (boxFinsetEquiv d n).toEmbedding =
          ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
            ⟨y, Ising.mem_boxFinset.mpr hy⟩} :
              Finset {z // z ∈ Ising.boxFinset d n}) := by
      ext z
      simp [a, b, boxFinsetEquiv]
    rw [hsupp]
    rw [hmap] at hrel
    rw [freeCorr, ite_eq_right]
    · exact hrel
    · intro h
      exact hxy (congrArg Subtype.val h)
  · intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy

theorem freeBoxTwoPoint_le_isingTorusAxis
    (i : Fin d) (beta : ℝ) (hbeta : 0 ≤ beta)
    (n r k : ℕ) (hrpos : 0 < r) (hrn : r ≤ n)
    (hside : 2 * (n + 1) < isingDyadicSide k) :
    freeBoxTwoPoint d n beta (Percolation.origin d) (Pi.single i (-(r : ℤ))) ≤
      isingTorusTwoPoint (k := k) beta 0 (isingTorusCoordinateShift i r) := by
  have hzero : Percolation.origin d ∈ box d n := origin_mem_box' n
  have hx : Pi.single i (-(r : ℤ)) ∈ box d n := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hrn
    · simp [Pi.single_eq_of_ne hji]
  have hne : Percolation.origin d ≠ Pi.single i (-(r : ℤ)) := by
    intro h
    have hi := congrFun h i
    simp [Percolation.origin, hrpos.ne'] at hi
  rw [freeBoxTwoPoint_eq_freeCorr beta n _ _ hzero hx hne]
  have htorus := freeCorr_le_isingTorusTwoPoint
    (S := Ising.boxFinset d n) (R := n)
    (fun _ hz => Ising.mem_boxFinset.mp hz) hside beta hbeta
    ⟨Percolation.origin d, Ising.mem_boxFinset.mpr hzero⟩
    ⟨Pi.single i (-(r : ℤ)), Ising.mem_boxFinset.mpr hx⟩
  rw [isingSiteToDyadicTorus_origin] at htorus
  have himage :
      isingSiteToDyadicTorus k (Pi.single i (-(r : ℤ))) =
        -isingTorusCoordinateShift i r := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [isingSiteToDyadicTorus, Pi.single_eq_same, Pi.neg_apply,
        isingTorusCoordinateShift_apply_same]
      change ((-(r : ℤ) : ℤ) : ZMod (2 ^ (k + 2))) = -(r : ZMod (2 ^ (k + 2)))
      rw [Int.cast_neg, Int.cast_natCast]
    · simp only [isingSiteToDyadicTorus, Pi.single_eq_of_ne hji,
        Pi.neg_apply, isingTorusCoordinateShift_apply_of_ne i j hji]
      change ((0 : ℤ) : ZMod (2 ^ (k + 2))) = -0
      rw [neg_zero, Int.cast_zero]
  rw [himage, isingTorusTwoPoint_origin_neg] at htorus
  exact htorus

theorem freeTwoPoint_axis_le_of_eventually_torus_le
    (i : Fin d) (beta : ℝ) (hbeta : 0 ≤ beta)
    (r : ℕ) (hr : 0 < r) (bound : ℝ)
    (hbound : ∀ᶠ k : ℕ in atTop,
      isingTorusTwoPoint (k := k) beta 0
        (isingTorusCoordinateShift i r) ≤ bound) :
    freeTwoPoint d beta (Percolation.origin d) (Pi.single i (-(r : ℤ))) ≤ bound := by
  let x : Site d := Pi.single i (-(r : ℤ))
  let A : Finset (Site d) := {Percolation.origin d, x}
  have hlim : Tendsto
      (fun n => freeBoxTwoPoint d n beta (Percolation.origin d) x) atTop
      (nhds (freeTwoPoint d beta (Percolation.origin d) x)) := by
    simpa [freeBoxTwoPoint, freeTwoPoint, A] using
      (integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta A)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop r] with n hrn
  have hside : ∀ᶠ k : ℕ in atTop, 2 * (n + 1) < isingDyadicSide k := by
    have htendsto : Tendsto isingDyadicSide atTop atTop := by
      unfold isingDyadicSide
      rw [Filter.tendsto_add_atTop_iff_nat]
      exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
    exact htendsto.eventually_gt_atTop (2 * (n + 1))
  obtain ⟨k, hkBound, hkSide⟩ := (hbound.and hside).exists
  exact (freeBoxTwoPoint_le_isingTorusAxis
    i beta hbeta n r k hr hrn hkSide).trans hkBound

theorem freeTwoPoint_axis_le_sparseGreenBound
    (hd : 2 < d) (beta : ℝ) (hbeta : 0 < beta)
    (hlt : beta < IsingFK.betaC (StatMech.Ising.magnetization d))
    (delta : ℝ) (hdelta : 0 < delta)
    (M : ℝ) (R : ℕ)
    (hgreen : ∀ (i : Fin d) (spacing count : ℕ), R < spacing →
      0 < count → ∀ᶠ k : ℕ in atTop,
        finiteTorusBlockDifferenceAverage
            (finiteTorusZeroModeGreen
              (isingTorusCharacterDispersion (d := d) (k := k)))
            (isingTorusSparseAxisBlock i spacing count) ≤
          M / count + delta)
    (i : Fin d) (count r : ℕ) (hcount : 2 ≤ count)
    (hrlarge : (R + 1) * (count - 1) ≤ r) :
    freeTwoPoint d beta (Percolation.origin d) (Pi.single i (-(r : ℤ))) ≤
      delta + (1 / beta) * (M / count + delta) := by
  let spacing := r / (count - 1)
  let endpoint := (count - 1) * spacing
  have hdenom : 0 < count - 1 := by omega
  have hspacingLower : R + 1 ≤ spacing := by
    apply (Nat.le_div_iff_mul_le hdenom).2
    simpa [mul_comm] using hrlarge
  have hspacing : R < spacing := by omega
  have hcountPos : 0 < count := by omega
  have hendpoint : endpoint ≤ r := by
    dsimp [endpoint, spacing]
    exact Nat.mul_div_le r (count - 1)
  have hrpos : 0 < r := by
    have : 0 < (R + 1) * (count - 1) := Nat.mul_pos (by omega) hdenom
    omega
  have hgreenEvent := hgreen i spacing count hspacing hcountPos
  have hzeroEvent := isingTorusZeroMode_eventually_small_subcritical
    (d := d) (by omega : 2 ≤ d) beta hbeta.le hlt delta hdelta
  have hhalf : ∀ᶠ k : ℕ in atTop, r ≤ 2 ^ (k + 1) := by
    have htendsto : Tendsto (fun k : ℕ => 2 ^ (k + 1)) atTop atTop := by
      rw [Filter.tendsto_add_atTop_iff_nat]
      exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
    exact htendsto.eventually_ge_atTop r
  have htorus : ∀ᶠ k : ℕ in atTop,
      isingTorusTwoPoint (k := k) beta 0 (isingTorusCoordinateShift i r) <
        delta + (1 / beta) * (M / count + delta) := by
    filter_upwards [hgreenEvent, hzeroEvent, hhalf] with k hgreenK hzeroK hhalfK
    have hmono := isingTorusTwoPoint_axis_antitone
      (k := k) i beta hbeta.le hendpoint hhalfK
    have hsparse :=
      isingTorusTwoPoint_sparseAxisEndpoint_le_greenBlockAverage
        (k := k) i beta hbeta spacing count hcountPos
          (hendpoint.trans hhalfK)
    calc
      isingTorusTwoPoint (k := k) beta 0 (isingTorusCoordinateShift i r) ≤
        isingTorusTwoPoint (k := k) beta 0 (isingTorusCoordinateShift i endpoint) := hmono
      _ ≤
          (finiteTorusFourierCoeff
              (fun z : IsingDyadicTorus d k =>
                isingTorusTwoPoint beta 0 z) 0).re /
            Fintype.card (IsingDyadicTorus d k) +
          (1 / beta) * finiteTorusBlockDifferenceAverage
            (finiteTorusZeroModeGreen
              (isingTorusCharacterDispersion (d := d) (k := k)))
            (isingTorusSparseAxisBlock i spacing count) := hsparse
      _ < delta + (1 / beta) * (M / count + delta) := by
        calc
          (finiteTorusFourierCoeff
                (fun z : IsingDyadicTorus d k =>
                  isingTorusTwoPoint beta 0 z) 0).re /
              Fintype.card (IsingDyadicTorus d k) +
            (1 / beta) * finiteTorusBlockDifferenceAverage
              (finiteTorusZeroModeGreen
                (isingTorusCharacterDispersion (d := d) (k := k)))
              (isingTorusSparseAxisBlock i spacing count) <
            delta + (1 / beta) * finiteTorusBlockDifferenceAverage
              (finiteTorusZeroModeGreen
                (isingTorusCharacterDispersion (d := d) (k := k)))
              (isingTorusSparseAxisBlock i spacing count) := by
            linarith
          _ ≤ delta + (1 / beta) * (M / count + delta) := by
            gcongr
  have htorusLe : ∀ᶠ k : ℕ in atTop,
      isingTorusTwoPoint (k := k) beta 0 (isingTorusCoordinateShift i r) ≤
        delta + (1 / beta) * (M / count + delta) := by
    filter_upwards [htorus] with k hk
    exact hk.le
  exact freeTwoPoint_axis_le_of_eventually_torus_le
    i beta hbeta.le r hrpos (delta + (1 / beta) * (M / count + delta)) htorusLe

theorem freeTwoPoint_negativeAxis_nonneg
    (i : Fin d) (beta : ℝ) (hbeta : 0 ≤ beta) (r : ℕ) (hr : 0 < r) :
    0 ≤ freeTwoPoint d beta (Percolation.origin d) (Pi.single i (-(r : ℤ))) := by
  let x : Site d := Pi.single i (-(r : ℤ))
  let A : Finset (Site d) := {Percolation.origin d, x}
  have hlim : Tendsto
      (fun n => freeBoxTwoPoint d n beta (Percolation.origin d) x) atTop
      (nhds (freeTwoPoint d beta (Percolation.origin d) x)) := by
    simpa [freeBoxTwoPoint, freeTwoPoint, A] using
      (integral_freeMeasure_spinProd_tendsto_freeState d beta hbeta A)
  change 0 ≤ freeTwoPoint d beta (Percolation.origin d) x
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop r] with n hrn
  have hzero : Percolation.origin d ∈ box d n := origin_mem_box' n
  have hx : x ∈ box d n := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [x] using hrn
    · simp [x, Pi.single_eq_of_ne hji]
  have hne : Percolation.origin d ≠ x := by
    intro h
    have hi := congrFun h i
    simp [x, Percolation.origin, hr.ne'] at hi
  rw [freeBoxTwoPoint_eq_freeCorr beta n _ _ hzero hx hne]
  exact freeCorr_nonneg d hbeta (Ising.boxFinset d n) _ _

/-- Quantitative `ε–K` decay along any coordinate axis `i : Fin d` of the critical
infinite-volume free-boundary two-point function at `IsingFK.betaC (magnetization d)`
in every dimension `d ≥ 3`. -/
theorem freeTwoPoint_axis_eventually_lt_at_isingFK_betaC
    (hd : 2 < d) (i : Fin d) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ K : ℕ, ∀ r : ℕ, K ≤ r →
      |freeTwoPoint d (IsingFK.betaC (StatMech.Ising.magnetization d))
        (Percolation.origin d) (Pi.single i (-(r : ℤ)))| < epsilon := by
  let betaC := IsingFK.betaC (StatMech.Ising.magnetization d)
  have hbetaC : 0 < betaC := by
    dsimp [betaC]
    rw [isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ d)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ d)
  let delta : ℝ := epsilon * betaC / (8 * (betaC + 1))
  have hdenom : 0 < 8 * (betaC + 1) := by positivity
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  obtain ⟨M, hM, R, hgreen⟩ :=
    isingTorusSparseGreenAverage_eventually_le hd delta hdelta
  obtain ⟨N, hN⟩ := exists_nat_gt (M / delta)
  let count := max 2 N
  have hcount : 2 ≤ count := le_max_left _ _
  have hcountPos : (0 : ℝ) < count := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hcount)
  have hratio : M / delta < (count : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_max_right 2 N))
  have hMcount : M / (count : ℝ) < delta := by
    apply (div_lt_iff₀ hcountPos).2
    have hmul := (div_lt_iff₀ hdelta).mp hratio
    simpa [mul_comm] using hmul
  let K := (R + 1) * (count - 1)
  refine ⟨K, ?_⟩
  intro r hrK
  have hrpos : 0 < r := by
    have hcountSub : 0 < count - 1 := by omega
    have hKpos : 0 < K := Nat.mul_pos (by omega) hcountSub
    omega
  let b : ℕ → ℝ := fun n => betaC - 1 / (n + 1 : ℝ)
  have hb : Tendsto b atTop (nhds betaC) := by
    simpa [b] using (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0)))
  have hbHalf : ∀ᶠ n : ℕ in atTop, betaC / 2 < b n :=
    (tendsto_order.mp hb).1 (betaC / 2) (by linarith)
  have hbLt : ∀ n : ℕ, b n < betaC := by
    intro n
    dsimp [b]
    have : 0 < (1 / (n + 1 : ℝ)) := by positivity
    linarith
  let errorBound : ℝ := delta + (2 / betaC) * (M / (count : ℝ) + delta)
  have herrorSmall : errorBound < epsilon := by
    have hsum : M / (count : ℝ) + delta < 2 * delta := by linarith
    have hfirst : errorBound < delta + (2 / betaC) * (2 * delta) := by
      dsimp [errorBound]
      gcongr
    have hdeltaEq : delta * (8 * (betaC + 1)) = epsilon * betaC := by
      dsimp [delta]
      have hne : betaC + 1 ≠ 0 := by linarith
      field_simp [hne]
    have hscaled : betaC * (delta + (2 / betaC) * (2 * delta)) < betaC * epsilon := by
      have heq : betaC * (delta + (2 / betaC) * (2 * delta)) = delta * (betaC + 4) := by
        have hne : betaC ≠ 0 := hbetaC.ne'
        field_simp [hne]
        ring
      rw [heq]
      calc
        delta * (betaC + 4) < delta * (8 * (betaC + 1)) := by nlinarith
        _ = epsilon * betaC := hdeltaEq
        _ = betaC * epsilon := by ring
    exact hfirst.trans (lt_of_mul_lt_mul_left hscaled hbetaC.le)
  have hleft := freeTwoPoint_tendsto_fromBelow
    (d := d) betaC hbetaC (Percolation.origin d) (Pi.single i (-(r : ℤ)))
  have hevent : ∀ᶠ n : ℕ in atTop,
      freeTwoPoint d (b n) (Percolation.origin d) (Pi.single i (-(r : ℤ))) ≤
        errorBound := by
    filter_upwards [hbHalf] with n hbn
    have hbpos : 0 < b n := (half_pos hbetaC).trans hbn
    have hsparse := freeTwoPoint_axis_le_sparseGreenBound
      hd (b n) hbpos (hbLt n) delta hdelta M R hgreen i count r
        hcount (by simpa [K] using hrK)
    have hinv : 1 / b n ≤ 2 / betaC := by
      have hone := one_div_le_one_div_of_le (half_pos hbetaC) hbn.le
      have heq : 1 / (betaC / 2) = 2 / betaC := by
        have hne : betaC ≠ 0 := hbetaC.ne'
        field_simp [hne]
      rwa [heq] at hone
    exact hsparse.trans (by
      dsimp [errorBound]
      gcongr)
  have hcritical :
      freeTwoPoint d betaC (Percolation.origin d) (Pi.single i (-(r : ℤ))) ≤
        errorBound :=
    le_of_tendsto hleft hevent
  have hnonneg := freeTwoPoint_negativeAxis_nonneg i betaC hbetaC.le r hrpos
  change |freeTwoPoint d betaC (Percolation.origin d) (Pi.single i (-(r : ℤ)))| < epsilon
  rw [abs_of_nonneg hnonneg]
  exact hcritical.trans_lt herrorSmall

/-- **Critical free-state axis correlation vanishing (`d ≥ 3`):**
in every dimension `d ≥ 3` and along every coordinate axis `i : Fin d`,
the infinite-volume free-boundary Ising two-point function at the critical inverse
temperature `Ising.betaC d` vanishes at large distance:
`⟨σ_0 σ_{-r e_i}⟩^{free}_{β_c(d)} → 0` as `r → ∞`. -/
theorem freeTwoPoint_axis_tendsto_zero_at_betaC (hd : 2 < d) (i : Fin d) :
    Tendsto
      (fun r : ℕ =>
        freeTwoPoint d (Ising.betaC d) (Percolation.origin d) (Pi.single i (-(r : ℤ))))
      atTop (nhds 0) := by
  rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ d)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := freeTwoPoint_axis_eventually_lt_at_isingFK_betaC hd i ε hε
  refine ⟨K, fun r hr => ?_⟩
  simpa [Real.dist_eq, sub_zero] using hK r hr

/-- **3D cubic Ising critical free-state axis correlation vanishing:**
along every coordinate axis `i : Fin 3`,
`⟨σ_0 σ_{-r e_i}⟩^{free}_{β_c(3)} → 0` as `r → ∞`. -/
theorem freeTwoPoint_axis_tendsto_zero_at_betaC_three (i : Fin 3) :
    Tendsto
      (fun r : ℕ =>
        freeTwoPoint 3 (Ising.betaC 3) (Percolation.origin 3) (Pi.single i (-(r : ℤ))))
      atTop (nhds 0) :=
  freeTwoPoint_axis_tendsto_zero_at_betaC (by omega : 2 < 3) i

end CriticalAxisDecay

end StatMech.Ising.Infrared
