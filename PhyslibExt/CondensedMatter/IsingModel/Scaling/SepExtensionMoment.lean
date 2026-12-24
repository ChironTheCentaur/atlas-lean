/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepExtension
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationGenerate

/-!
# Separated densities to separated moments (rung E4 of the extension step)

The last sentence of Qiu's paragraph (`angle.tex`, l.200) in moment form: once the separated
density `S` of the limit moments (`IsSepDensity`) is invariant under the coordinate-plane
rotation on `𝒞_k`, the limit moments `isingMoment` of every tuple of tests with pairwise
disjoint closed supports are invariant (`RotInvariantSep` of `coordRot`, the hypothesis shape of
the angular induction, #1202).

* `planeRot_measurePreserving`: `planeRot i j s` preserves Lebesgue measure (orthogonal matrix
  `planeMat`, `|det| = 1`).
* `exists_sepProdTest`: continuous tests supported in a box with pairwise disjoint closed
  supports are `δ`-separated for some `δ > 0` (compactness).
* `rotInvariantSep_of_density`: `S ∘ R_θ = S` on `𝒞_k` for every `θ` gives
  `RotInvariantSep (isingMoment hd) (coordRot hij).rot k`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Matrix
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.LatticeReflection

variable {d k : ℕ}

/-! ## Rotations preserve Lebesgue measure -/

theorem planeRot_measurePreserving {i j : Fin d} (hij : i ≠ j) (s : ℝ) :
    MeasurePreserving (planeRot i j s) volume volume := by
  set f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (planeMat i j s) with hf
  have hfe : ⇑f = planeRot i j s := funext fun z => by
    rw [hf, Matrix.toLin'_apply, planeMat_mulVec]
  have hdet2 : (planeMat (d := d) i j s).det * (planeMat i j s).det = 1 := by
    have := congrArg Matrix.det (planeMat_orth (d := d) hij s)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have habs : |(planeMat (d := d) i j s).det| = 1 := by
    have h := abs_mul_self ((planeMat (d := d) i j s).det)
    rw [hdet2] at h
    have h0 : 0 ≤ |(planeMat (d := d) i j s).det| := abs_nonneg _
    nlinarith [sq_nonneg (|(planeMat (d := d) i j s).det| - 1), abs_mul_abs_self
      ((planeMat (d := d) i j s).det)]
  have hdet : LinearMap.det f = (planeMat (d := d) i j s).det := by rw [hf, LinearMap.det_toLin']
  have hne : LinearMap.det f ≠ 0 := by
    rw [hdet]; intro h; rw [h, abs_zero] at habs; exact zero_ne_one habs
  refine ⟨hfe ▸ f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [← hfe, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet, abs_inv, habs,
    inv_one, ENNReal.ofReal_one, one_smul]

/-! ## Disjoint closed supports are separated -/

theorem isCompact_tsupport_of_supportedIn {f : (Fin d → ℝ) → ℝ} {N : ℝ} (hs : SupportedIn N f) :
    IsCompact (tsupport f) := by
  have hK : IsCompact (Set.pi univ fun _ : Fin d => Icc (-N) N) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (isClosed_tsupport f) (closure_minimal ?_ hK.isClosed)
  intro y hy
  simp only [Set.mem_pi, mem_univ, mem_Icc, forall_const]
  exact fun l => abs_le.1 (hs y hy l)

/-- **Disjoint closed supports in a box are `δ`-separated.** -/
theorem exists_sepProdTest {h : Fin k → (Fin d → ℝ) → ℝ} {N : ℝ} (hc : ∀ i, Continuous (h i))
    (hs : ∀ i, SupportedIn N (h i))
    (hdis : Pairwise fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) :
    ∃ δ > 0, SepProdTest δ h := by
  have hpair : ∀ p : Fin k × Fin k, ∃ r : ℝ, 0 < r ∧ (p.1 ≠ p.2 → ∀ y y', h p.1 y ≠ 0 →
      h p.2 y' ≠ 0 → r ≤ dist y y') := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h' => (h' hp).elim⟩
    obtain ⟨r, hr0, hr⟩ := Metric.exists_pos_forall_lt_edist
      (isCompact_tsupport_of_supportedIn (hs p.1)) (isClosed_tsupport _) (hdis hp)
    refine ⟨r, by exact_mod_cast hr0, fun _ y y' hy hy' => ?_⟩
    have hlt := hr y (subset_tsupport _ hy) y' (subset_tsupport _ hy')
    rw [edist_dist] at hlt
    have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hlt
    simpa using this.le
  choose r hr using hpair
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, hc, fun i => i.elim0⟩
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne r, (Finset.lt_inf'_iff hne).2 fun p _ => (hr p).1, hc,
    fun i i' hii y y' hy hy' => ?_⟩
  exact (Finset.inf'_le r (Finset.mem_univ (i, i'))).trans ((hr (i, i')).2 hii y y' hy hy')

/-! ## Density invariance gives moment invariance -/

/-- The slotwise chart rotation. -/
noncomputable def slotRot {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    (Fin k → Fin d → ℝ) → (Fin k → Fin d → ℝ) :=
  fun x l => (coordRot hij).rot θ (x l)

theorem slotRot_measurePreserving {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    MeasurePreserving (slotRot (k := k) hij θ) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) fun _ =>
    planeRot_measurePreserving hij (-θ)

theorem slotRot_measurableEmbedding {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    MeasurableEmbedding (slotRot (k := k) hij θ) :=
  (Homeomorph.piCongrRight fun _ : Fin k => (coordRot hij).homeo θ).toMeasurableEquiv.measurableEmbedding

/-- Off `𝒞_k`, a product of tests with pairwise disjoint closed supports vanishes. -/
theorem prod_eq_zero_of_not_mem_sepSet {h : Fin k → (Fin d → ℝ) → ℝ}
    (hdis : Pairwise fun i j => Disjoint (tsupport (h i)) (tsupport (h j)))
    {x : Fin k → Fin d → ℝ} (hx : x ∉ sepSet d k) : ∏ i, h i (x i) = 0 := by
  simp only [sepSet, mem_ofPred_eq, Pairwise, not_forall, not_not] at hx
  obtain ⟨a, b, hab, heq⟩ := hx
  by_contra hne
  have ha : h a (x a) ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ a) h0)
  have hb : h b (x b) ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ b) h0)
  rw [← heq] at hb
  exact Set.disjoint_left.1 (hdis hab) (subset_tsupport _ ha) (subset_tsupport _ hb)

/-- **Odd orders, moment form** (rung E4): invariance of the separated density under the
coordinate-plane rotation on `𝒞_k` gives `RotInvariantSep` of the limit moments. -/
theorem rotInvariantSep_of_density {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) {i j : Fin d} (hij : i ≠ j)
    (hinv : ∀ θ : ℝ, ∀ x ∈ sepSet d k, S (slotRot hij θ x) = S x) :
    RotInvariantSep (isingMoment hd) (coordRot hij).rot k := by
  intro N h θ hN hc hs hsθ hdis
  set C := coordRot hij
  have hdis0 := disjoint_of_rot C θ hdis
  obtain ⟨δ, hδ, hsep⟩ := exists_sepProdTest (fun l => (hc l).comp (C.continuous_rot θ)) hsθ hdis
  obtain ⟨δ', hδ', hsep'⟩ := exists_sepProdTest hc hs hdis0
  rw [hS.2 δ hδ (fun _ => N) (fun _ => hN) _ hsep hsθ, hS.2 δ' hδ' _ (fun _ => hN) _ hsep' hs]
  have hpt : ∀ x : Fin k → Fin d → ℝ, S x * ∏ l, (h l ∘ C.rot θ) (x l) =
      (fun y => S y * ∏ l, h l (y l)) (slotRot hij θ x) := by
    intro x
    by_cases hx : x ∈ sepSet d k
    · simp only [Function.comp, slotRot]
      rw [← hinv θ x hx]
    · have h0 : ∏ l, (h l ∘ C.rot θ) (x l) = 0 := prod_eq_zero_of_not_mem_sepSet hdis hx
      have h1 : ∏ l, h l (slotRot hij θ x l) = 0 := h0
      simp only [h0, h1, mul_zero]
  simp_rw [hpt]
  exact (slotRot_measurePreserving hij θ).integral_comp (slotRot_measurableEmbedding hij θ)
    (fun y => S y * ∏ l, h l (y l))

end StatMech.Ising.Scaling.SepExtension
