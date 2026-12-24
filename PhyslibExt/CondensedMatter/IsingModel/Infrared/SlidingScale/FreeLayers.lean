/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.LayerSums
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.BondReflection
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical

/-!
# Reflection positivity of the free Ising two-point function on layers

For the free-boundary infinite-volume Ising state at `β ≥ 0` and zero field, with two-point function
`G = freePhysTwoPoint d β`:

* `integral_spin_mul_spin`: `⟨σ_x σ_y⟩ = G (y - x)` for all sites, at every `β ≥ 0`, by Griffiths
  monotonicity in the volume;
* `site_quadForm_nonneg`: `∑ c_i c_j G (x_j - θ x_i) ≥ 0` for points of a closed half space and the
  reflection `θ` in a site plane (coordinate or diagonal);
* `bond_quadForm_nonneg`: the same for a bond plane `x_i = 1/2`;
* `layerRP_site`, `layerRP_bond`, `layerRP_diag`: these three facts in the layer form `LayerRP` for
  the hyperplanes `x_0 = 0`, `x_0 = 1/2` and `x_0 = x_{j+1}` of `ℤ^(D+1)`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
open StatMech.Lattice StatMech.Sharpness StatMech.Ising StatMech.Ising.Infrared
open StatMech.Ising.Triviality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ} {β : ℝ}

/-- The free zero-field state at `β`. -/
noncomputable abbrev freeSt (d : ℕ) (β : ℝ) : Measure (ConfigSpace (Site d)) :=
  (freeState d β 0 : Measure (ConfigSpace (Site d)))

lemma tendsto_freeBox (hβ : 0 ≤ β) (x y : Site d) :
    Tendsto (fun n => freeBoxTwoPoint d n β x y) atTop (𝓝 (freeTwoPoint d β x y)) := by
  simpa [freeBoxTwoPoint, freeTwoPoint] using
    integral_freeMeasure_spinProd_tendsto_freeState d β hβ {x, y}

/-- **Translation invariance of the free two-point function**, `β ≥ 0`. -/
theorem freeTwoPoint_eq_sub (hβ : 0 ≤ β) {x y : Site d} (hxy : x ≠ y) :
    freeTwoPoint d β x y = freePhysTwoPoint d β (y - x) := by
  have hbox : ∀ z : Site d, ∃ R, z ∈ box d R := fun z => by
    obtain ⟨R, hR⟩ := Lattice.finite_subset_box ({z} : Set (Site d)) (Set.finite_singleton z)
    exact ⟨R, hR rfl⟩
  obtain ⟨Rx, hx⟩ := hbox x
  obtain ⟨Ry, hy⟩ := hbox y
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto (tendsto_freeBox hβ x y) ?_
    filter_upwards [eventually_ge_atTop (max Rx Ry)] with n hn
    rw [freeBoxTwoPoint_eq_freeCorr_sub β n x y (box_mono d (le_of_max_le_left hn) hx)
      (box_mono d (le_of_max_le_right hn) hy) hxy]
    exact freeCorr_le_freePhysTwoPoint_sub hβ _ _ _
  · have hne : y - x ≠ Percolation.origin d := fun h => hxy (sub_eq_zero.mp h).symm
    have hG : freePhysTwoPoint d β (y - x) = freeTwoPoint d β (Percolation.origin d) (y - x) := by
      simp [freePhysTwoPoint, hne]
    rw [hG]
    obtain ⟨R, hR⟩ := hbox (y - x)
    refine le_of_tendsto (tendsto_freeBox hβ _ _) ?_
    filter_upwards [eventually_ge_atTop R] with n hn
    have h0 : Percolation.origin d ∈ box d n := Ising.origin_mem_box n
    rw [freeBoxTwoPoint_eq_freeCorr_sub β n _ _ h0 (box_mono d hn hR) (Ne.symm hne),
      ← freeCorr_translate β _ x]
    obtain ⟨N, hN⟩ := Lattice.finite_subset_box
      (↑((boxFinset d n).image fun z => z + x) : Set (Site d)) (Finset.finite_toSet _)
    refine ge_of_tendsto (tendsto_freeBox hβ x y) ?_
    filter_upwards [eventually_ge_atTop (max N (max Rx Ry))] with m hm
    have hsub : ((boxFinset d n).image fun z => z + x) ⊆ boxFinset d m := fun z hz =>
      mem_boxFinset.mpr (box_mono d (le_of_max_le_left hm) (hN hz))
    have hm' := le_of_max_le_right hm
    rw [freeBoxTwoPoint_eq_freeCorr_sub β m x y (box_mono d (le_of_max_le_left hm') hx)
      (box_mono d (le_of_max_le_right hm') hy) hxy]
    refine (freeCorr_mono_subset hβ hsub _ _).trans_eq ?_
    congr 1
    · apply Subtype.ext
      exact zero_add x
    · apply Subtype.ext
      exact sub_add_cancel y x

/-- `⟨σ_x σ_y⟩ = G (y - x)` in the free state, `β ≥ 0`. -/
theorem integral_spin_mul_spin (hβ : 0 ≤ β) (x y : Site d) :
    ∫ ω, spin ω x * spin ω y ∂(freeSt d β) = freePhysTwoPoint d β (y - x) := by
  by_cases hxy : x = y
  · subst hxy
    have : x - x = Percolation.origin d := sub_self x
    rw [this]
    simp only [spin_sq, integral_const, smul_eq_mul, mul_one, probReal_univ, freePhysTwoPoint,
      ↓reduceIte]
  · rw [← freeTwoPoint_eq_sub hβ hxy, freeTwoPoint]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [spinProd]
    rw [prod_pair hxy]

lemma continuous_spinAt (x : Site d) : Continuous fun ω : ConfigSpace (Site d) => spin ω x :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

/-- The spin at `x` as a bounded continuous function. -/
noncomputable def spinB (x : Site d) : ConfigSpace (Site d) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ω => spin ω x, continuous_spinAt x⟩

@[simp] lemma spinB_apply (x : Site d) (ω : ConfigSpace (Site d)) : spinB x ω = spin ω x := rfl

/-- The linear observable `∑ c_i σ_{x_i}`. -/
noncomputable def linObs {ι : Type*} (T : Finset ι) (c : ι → ℝ) (x : ι → Site d) :
    ConfigSpace (Site d) →ᵇ ℝ := ∑ i ∈ T, c i • spinB (x i)

lemma linObs_apply {ι : Type*} (T : Finset ι) (c : ι → ℝ) (x : ι → Site d)
    (ω : ConfigSpace (Site d)) : linObs T c x ω = ∑ i ∈ T, c i * spin ω (x i) := by
  simp [linObs]

/-- The reflected square of a linear observable is a quadratic form in `G`. -/
lemma integral_linObs (hβ : 0 ≤ β) {ι : Type*} (T : Finset ι) (c : ι → ℝ) (x : ι → Site d)
    (θ : Site d → Site d) :
    ∫ ω, linObs T c x (ω ∘ θ) * linObs T c x ω ∂(freeSt d β) =
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * freePhysTwoPoint d β (x j - θ (x i)) := by
  have hint : ∀ a b : Site d, Integrable (fun ω => spin ω a * spin ω b) (freeSt d β) :=
    fun a b => (spinB a * spinB b).integrable _
  have h1 : ∀ ω : ConfigSpace (Site d), linObs T c x (ω ∘ θ) * linObs T c x ω =
      ∑ i ∈ T, ∑ j ∈ T, c i * c j * (spin ω (θ (x i)) * spin ω (x j)) := fun ω => by
    rw [linObs_apply, linObs_apply, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change c i * spin ω (θ (x i)) * (c j * spin ω (x j)) = _
    ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint _ _).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint _ _).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_spin_mul_spin hβ]

lemma dependsOn_linObs {ι : Type*} {T : Finset ι} {c : ι → ℝ} {x : ι → Site d}
    {S : Set (Site d)} (hx : ∀ i ∈ T, x i ∈ S) :
    LatticeReflection.DependsOn S (linObs T c x) := fun ω ω' h => by
  rw [linObs_apply, linObs_apply]
  refine sum_congr rfl fun i hi => ?_
  simp only [spin, h _ (hx i hi)]

/-- **Site-plane reflection positivity** of the free two-point function. -/
theorem site_quadForm_nonneg (hβ : 0 ≤ β) (R : SiteReflection d) {ι : Type*} (T : Finset ι)
    (c : ι → ℝ) (x : ι → Site d) (hx : ∀ i ∈ T, 0 ≤ R.ℓ (x i)) :
    0 ≤ ∑ i ∈ T, ∑ j ∈ T, c i * c j * freePhysTwoPoint d β (x j - R.θ (x i)) := by
  rw [← integral_linObs hβ T c x R.θ]
  exact R.freeState_refl_nonneg β 0 _ (dependsOn_linObs hx)

/-- **Bond-plane reflection positivity** of the free two-point function, plane `x_i = 1/2`. -/
theorem bond_quadForm_nonneg (hβ : 0 ≤ β) (i₀ : Fin d) {ι : Type*} (T : Finset ι)
    (c : ι → ℝ) (x : ι → Site d) (hx : ∀ i ∈ T, 0 < x i i₀) :
    0 ≤ ∑ i ∈ T, ∑ j ∈ T, c i * c j * freePhysTwoPoint d β (x j - bondθ i₀ 0 (x i)) := by
  rw [← integral_linObs hβ T c x (bondθ i₀ 0)]
  set F := linObs T c x
  have hcont : Continuous (bondActAt i₀ 0 : ConfigSpace (Site d) → ConfigSpace (Site d)) :=
    continuous_pi fun _ => continuous_apply _
  let P : C(ConfigSpace (Site d), ℝ) :=
    ⟨fun ω => F (bondActAt i₀ 0 ω) * F ω, (F.continuous.comp hcont).mul F.continuous⟩
  have hlim := tendsto_integral_of_tendsto_spinProd (fun n => slabMeasure i₀ n β) (freeSt d β)
    (fun A => tendsto_slabMeasure_spinProd i₀ _ hβ A) P
  exact ge_of_tendsto' hlim fun n => slabMeasure_bondRefl_nonneg i₀ n _ hβ F (dependsOn_linObs hx)

/-! ### Layers of `ℤ^(D+1)` -/

variable {D : ℕ}

/-- The point `(n + h v, v)` of `ℤ^(D+1)`: height `n` over the hypersurface `x_0 = h v`. -/
def layerPt (h : (Fin D → ℤ) → ℤ) (n : ℤ) (v : Fin D → ℤ) : Site (D + 1) :=
  Fin.cons (n + h v) v

@[simp] lemma layerPt_zero (h : (Fin D → ℤ) → ℤ) (n : ℤ) (v : Fin D → ℤ) :
    layerPt h n v 0 = n + h v := rfl

@[simp] lemma layerPt_succ (h : (Fin D → ℤ) → ℤ) (n : ℤ) (v : Fin D → ℤ) (i : Fin D) :
    layerPt h n v i.succ = v i := rfl

/-- `G` on the layers over `x_0 = h v`. -/
noncomputable def layerG (D : ℕ) (β : ℝ) (h : (Fin D → ℤ) → ℤ) (n : ℤ) (v : Fin D → ℤ) : ℝ :=
  freePhysTwoPoint (D + 1) β (layerPt h n v)

/-- A quadratic form over pairs (height, point) in the order used by `LayerRP`. -/
lemma sum_heights_points (M N : ℕ) (F : ℕ × (Fin D → ℤ) → ℕ × (Fin D → ℤ) → ℝ) :
    ∑ p ∈ range M ×ˢ cube D N, ∑ p' ∈ range M ×ˢ cube D N, F p p' =
      ∑ i ∈ range M, ∑ j ∈ range M, ∑ k ∈ cube D N, ∑ k' ∈ cube D N, F (i, k) (j, k') := by
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [sum_product]
  exact sum_congr rfl fun j _ => sum_comm

theorem layerRP_site (hβ : 0 ≤ β) (a : ℕ → ℕ) :
    LayerRP (fun n : ℕ => layerG D β 0 n) 0 a := fun M N c => by
  have h := site_quadForm_nonneg hβ (LatticeReflection.coordRefl (0 : Fin (D + 1)))
    (range M ×ˢ cube D N) (fun p => c p.1 p.2) (fun p => layerPt 0 (a p.1) p.2)
    (fun p _ => by simp [LatticeReflection.coordRefl])
  rw [sum_heights_points] at h
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun k' _ => ?_)
  simp only [layerG]
  congr 2
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [LatticeReflection.coordRefl]; ring
  · simp [LatticeReflection.coordRefl]

theorem layerRP_bond (hβ : 0 ≤ β) (a : ℕ → ℕ) :
    LayerRP (fun n : ℕ => layerG D β 0 ((n + 1 : ℕ) : ℤ)) 0 a := fun M N c => by
  have h := bond_quadForm_nonneg hβ (0 : Fin (D + 1)) (range M ×ˢ cube D N)
    (fun p => c p.1 p.2) (fun p => layerPt 0 ((a p.1 : ℤ) + 1) p.2) (fun p _ => by simp)
  rw [sum_heights_points] at h
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun k' _ => ?_)
  simp only [layerG]
  congr 2
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [bondθ]; ring
  · simp [bondθ]

theorem layerRP_diag (hβ : 0 ≤ β) (j₀ : Fin D) (a : ℕ → ℕ) :
    LayerRP (fun n : ℕ => layerG D β (fun v => v j₀) n) (Pi.single j₀ 1) a := fun M N c => by
  have h := site_quadForm_nonneg hβ (LatticeReflection.diagRefl (Fin.succ_ne_zero j₀).symm)
    (range M ×ˢ cube D N) (fun p => c p.1 p.2) (fun p => layerPt (fun v => v j₀) (a p.1) p.2)
    (fun p _ => by simp [LatticeReflection.diagRefl])
  rw [sum_heights_points] at h
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun k' _ => ?_)
  simp only [layerG]
  congr 2
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [LatticeReflection.diagRefl]; ring
  · by_cases hl : l = j₀
    · subst hl; simp [LatticeReflection.diagRefl]; ring
    · have h1 : l.succ ≠ j₀.succ := fun h => hl (Fin.succ_injective _ h)
      simp [LatticeReflection.diagRefl, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l) h1, hl]

end StatMech.Ising.Infrared.SlidingScale
