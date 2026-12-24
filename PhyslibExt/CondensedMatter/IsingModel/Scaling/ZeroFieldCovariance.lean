/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.DingSongSun
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound

/-!
# `U₄(u, v, W, W) ≤ 0` for Signed `W` in Infinite Volume

The Ding–Song–Sun covariance inequality (`DingSongSun`) gives, on a finite graph,
`⟨σ_u σ_v W²⟩ ≤ ⟨σ_u σ_v⟩ ⟨W²⟩ + 2 ⟨σ_u W⟩ ⟨σ_v W⟩` for every real combination `W` of spins. Here
this passes to the free state on `ℤ^d` at zero field, for every `β ≥ 0`
(`freeState_spin_mul_sq_le`), and so to the critical free state (`critFree_spin_mul_sq_le`).

It is one input of the prediction bound of `PredictionGrowth`. That bound is still a hypothesis
there: this file does not prove it.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising.Criticality
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- A configuration of the box, extended by `false`. -/
noncomputable def extendBox (n : ℕ) (s : ConfigSpace {v : Site d // v ∈ boxFinset d n}) :
    ConfigSpace (Site d) := fun x => if h : x ∈ boxFinset d n then s ⟨x, h⟩ else false

lemma spin_extendBox {n : ℕ} (s : ConfigSpace {v : Site d // v ∈ boxFinset d n}) {x : Site d}
    (h : x ∈ boxFinset d n) : spin (extendBox n s) x = spin s ⟨x, h⟩ := by
  simp [spin, extendBox, h]

/-- The zero field expectation of the box, on observables of the full lattice. -/
noncomputable def boxExp (d n : ℕ) (β : ℝ) (F : ConfigSpace (Site d) → ℝ) : ℝ :=
  expJ (graphS d (boxFinset d n)).edgeFinset (fun _ => β) 0 fun s => F (extendBox n s)

lemma boxExp_spinProd {n : ℕ} (β : ℝ) {B : Finset (Site d)} (hB : B ⊆ boxFinset d n) :
    boxExp d n β (spinProd B) =
      ∫ ω, spinProd B ω ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) := by
  rw [integral_freeMeasure_eq_expectationJ β hB, expectationJ_eq_expJ]
  unfold boxExp
  simp only [mul_one]
  change expJ _ _ 0 _ = expJ _ _ 0 _
  congr 1
  ext s
  unfold spinProd
  rw [← Finset.prod_attach]
  symm
  refine Finset.prod_bij (fun x hx => ⟨x.1, Finset.mem_subtype.1 hx⟩) (fun _ _ => mem_attach _ _)
    (fun x _ y _ h => Subtype.ext (congrArg (fun z => z.1) h))
    (fun x _ => ⟨⟨x.1, hB x.2⟩, Finset.mem_subtype.2 x.2, rfl⟩) fun x _ => ?_
  exact (spin_extendBox s x.2).symm

/-- Box expectations of local observables converge to the free state. -/
lemma tendsto_boxExp {β : ℝ} (hβ : 0 ≤ β) {f : C(ConfigSpace (Site d), ℝ)}
    (hf : f ∈ spinProdAlg d) :
    Tendsto (fun n => boxExp d n β f) atTop
      (𝓝 (∫ ω, f ω ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) := by
  change f ∈ Submodule.span ℝ (Set.range (spinProdCM (d := d))) at hf
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨B, rfl⟩ := hx
    refine (freeMeasure_spinProd_tendsto hβ B).congr' ?_
    filter_upwards [eventually_subset_boxFinset B] with n hn
    exact (boxExp_spinProd β hn).symm
  | zero => simp [boxExp, expJ]
  | add f g _ _ hf hg =>
    simp only [ContinuousMap.add_apply]
    rw [integral_add (integrable_continuousMap _ f) (integrable_continuousMap _ g)]
    refine (hf.add hg).congr fun n => ?_
    exact (InterfaceFreeEnergyUpper.expJ_add _ _ _ _ _).symm
  | smul c f _ hf =>
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    refine (hf.const_mul c).congr fun n => ?_
    unfold boxExp expJ
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

/-- **`U₄(u, v, W, W) ≤ 0` for the free state** at zero field and any `β ≥ 0`, for every finite
real combination `W = ∑_{x ∈ A} w_x σ_x`, signs allowed. -/
theorem freeState_spin_mul_sq_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset (Site d)) (w : Site d → ℝ)
    (u v : Site d) :
    ∫ ω, spin ω u * spin ω v * (∑ x ∈ A, w x * spin ω x) ^ 2
        ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) ≤
      (∫ ω, spin ω u * spin ω v ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) *
          ∫ ω, (∑ x ∈ A, w x * spin ω x) ^ 2
            ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) +
        2 * (∫ ω, spin ω u * ∑ x ∈ A, w x * spin ω x
            ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))) *
          ∫ ω, spin ω v * ∑ x ∈ A, w x * spin ω x
            ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) := by
  let S : Site d → C(ConfigSpace (Site d), ℝ) := fun x => spinProdCM {x}
  have hS : ∀ x, S x ∈ spinProdAlg d := fun x => Submodule.subset_span ⟨{x}, rfl⟩
  have hSx : ∀ x ω, S x ω = spin ω x := fun x ω => by simp [S, spinProdCM, spinProd]
  let W : C(ConfigSpace (Site d), ℝ) := ∑ x ∈ A, w x • S x
  have hW : W ∈ spinProdAlg d :=
    Subalgebra.sum_mem _ fun x _ => Subalgebra.smul_mem _ (hS x) _
  have hWx : ∀ ω, W ω = ∑ x ∈ A, w x * spin ω x := fun ω => by
    simp [W, ContinuousMap.sum_apply, hSx]
  have t1 := tendsto_boxExp hβ (mul_mem (mul_mem (hS u) (hS v)) (pow_mem hW 2))
  have t2 := tendsto_boxExp hβ (mul_mem (hS u) (hS v))
  have t3 := tendsto_boxExp hβ (pow_mem hW 2)
  have t4 := tendsto_boxExp hβ (mul_mem (hS u) hW)
  have t5 := tendsto_boxExp hβ (mul_mem (hS v) hW)
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, hSx, hWx] at t1 t2 t3 t4 t5
  refine le_of_tendsto_of_tendsto t1 ((t2.mul t3).add ((t4.const_mul 2).mul t5)) ?_
  filter_upwards [eventually_subset_boxFinset (insert u (insert v A))] with n hn
  have hu : u ∈ boxFinset d n := hn (by simp)
  have hv : v ∈ boxFinset d n := hn (by simp)
  have hA : A ⊆ boxFinset d n := fun x hx => hn (by simp [hx])
  have hsum : ∀ s : ConfigSpace {v : Site d // v ∈ boxFinset d n},
      ∑ x ∈ A, w x * spin (extendBox n s) x =
        ∑ x : {v : Site d // v ∈ boxFinset d n}, (if x.1 ∈ A then w x.1 else 0) * spin s x := by
    intro s
    have e : ∀ x : {v : Site d // v ∈ boxFinset d n},
        (if x.1 ∈ A then w x.1 else 0) * spin s x =
          (fun y => if y ∈ A then w y * spin (extendBox n s) y else 0) x.1 := by
      intro x
      by_cases h : x.1 ∈ A <;> simp [h, spin_extendBox s x.2]
    simp_rw [e]
    rw [Finset.sum_coe_sort (boxFinset d n)
      (fun y => if y ∈ A then w y * spin (extendBox n s) y else 0), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hA]
  have key := DingSongSun.expJ_spin_mul_sq_le (graphS d (boxFinset d n)).edgeFinset
    (fun _ => β) (fun _ _ => hβ) (fun x => if x.1 ∈ A then w x.1 else 0) ⟨u, hu⟩ ⟨v, hv⟩
  simp only [← hsum, ← spin_extendBox _ hu, ← spin_extendBox _ hv] at key
  simp only [boxExp, ContinuousMap.mul_apply, ContinuousMap.pow_apply, hSx, hWx]
  exact key

/-- `U₄(u, v, W, W) ≤ 0` for the critical free state. -/
theorem critFree_spin_mul_sq_le (A : Finset (Site d)) (w : Site d → ℝ) (u v : Site d) :
    ∫ ω, spin ω u * spin ω v * (∑ x ∈ A, w x * spin ω x) ^ 2 ∂(critFree d) ≤
      (∫ ω, spin ω u * spin ω v ∂(critFree d)) *
          ∫ ω, (∑ x ∈ A, w x * spin ω x) ^ 2 ∂(critFree d) +
        2 * (∫ ω, spin ω u * ∑ x ∈ A, w x * spin ω x ∂(critFree d)) *
          ∫ ω, spin ω v * ∑ x ∈ A, w x * spin ω x ∂(critFree d) :=
  freeState_spin_mul_sq_le (betaC_nonneg d) A w u v

end StatMech.Ising.Scaling.Field
