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
* `bandSep_of_density`: the band shift identity of `S` on `𝒞_k` gives `BandSep` (the rotated
  density integral `densInt` is continuous and `2π`-periodic, then `band_of_shift`).
* `rotInvariantSep_of_open`, `bandSep_of_open`: the same from a nonempty open `U ⊆ 𝒞_k` when
  `S` is real analytic on `𝒞_k` (analytic propagation + connectedness, `SepExtension`). These are
  what Qiu's "shrink the tests to points" step must feed: invariance (odd) or band form (even)
  of `θ ↦ S (R_θ x)` for `x` in an open set.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Matrix Complex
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

theorem continuous_slot {R : SiteReflection d} {ρ : RealReflection R} (C : ChartRot ρ) :
    Continuous fun p : ℝ × (Fin k → Fin d → ℝ) => fun l => C.rot p.1 (p.2 l) := by
  refine continuous_pi fun l => ?_
  have hc : Continuous fun p : ℝ × (Fin d → ℝ) => C.rot p.1 p.2 := C.smooth.continuous
  exact hc.comp (continuous_fst.prodMk ((continuous_apply l).comp continuous_snd))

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
theorem rotInvariantSep_of_density [MomentScales d] {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ}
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

/-! ## Even orders: the band form of the moments -/

theorem slotRot_add {i j : Fin d} (hij : i ≠ j) (s t : ℝ) (x : Fin k → Fin d → ℝ) :
    slotRot hij s (slotRot hij t x) = slotRot hij (s + t) x :=
  funext fun l => (coordRot hij).add s t (x l)

theorem slotRot_zero {i j : Fin d} (hij : i ≠ j) (x : Fin k → Fin d → ℝ) :
    slotRot hij 0 x = x :=
  funext fun l => (coordRot hij).zero (x l)

theorem slotRot_periodic {i j : Fin d} (hij : i ≠ j) :
    Function.Periodic (fun θ => slotRot (k := k) hij θ) (2 * Real.pi) := by
  intro θ
  funext x l m
  show planeRot i j (-(θ + 2 * Real.pi)) (x l) m = planeRot i j (-θ) (x l) m
  have : -(θ + 2 * Real.pi) = -θ - 2 * Real.pi := by ring
  rw [this]
  simp only [planeRot, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem continuous_slotRot_joint {i j : Fin d} (hij : i ≠ j) :
    Continuous fun p : ℝ × (Fin k → Fin d → ℝ) => slotRot hij p.1 p.2 :=
  continuous_slot (coordRot hij)

theorem slotRot_mem_sepSet {i j : Fin d} (hij : i ≠ j) (θ : ℝ) {x : Fin k → Fin d → ℝ}
    (hx : x ∈ sepSet d k) : slotRot hij θ x ∈ sepSet d k := by
  intro a b hab h
  apply hx hab
  have ea := slotRot_add hij (-θ) θ x
  rw [neg_add_cancel, slotRot_zero] at ea
  rw [← ea]
  exact congrArg (fun z => (coordRot hij).rot (-θ) z) h

/-- The rotated density integral `g θ = ∫ S (R_θ y) ∏ h_l (y_l) dy`. -/
noncomputable def densInt (S : (Fin k → Fin d → ℝ) → ℝ) {i j : Fin d} (hij : i ≠ j)
    (h : Fin k → (Fin d → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ y, S (slotRot hij θ y) * ∏ l, h l (y l)

section densInt

variable {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ} {i j : Fin d} (hij : i ≠ j)
  {h : Fin k → (Fin d → ℝ) → ℝ} {N : ℝ}

/-- The product of closed supports. -/
def suppBox (h : Fin k → (Fin d → ℝ) → ℝ) : Set (Fin k → Fin d → ℝ) :=
  Set.pi univ fun l => tsupport (h l)

theorem isCompact_suppBox (hs : ∀ l, SupportedIn N (h l)) : IsCompact (suppBox h) :=
  isCompact_univ_pi fun l => isCompact_tsupport_of_supportedIn (hs l)

theorem suppBox_subset (hdis : Pairwise fun a b => Disjoint (tsupport (h a)) (tsupport (h b))) :
    suppBox h ⊆ sepSet d k := by
  intro y hy a b hab heq
  have ha := hy a (mem_univ _)
  have hb := hy b (mem_univ _)
  rw [← heq] at hb
  exact Set.disjoint_left.1 (hdis hab) ha hb

theorem prod_eq_zero_of_not_mem_suppBox {y : Fin k → Fin d → ℝ} (hy : y ∉ suppBox h) :
    ∏ l, h l (y l) = 0 := by
  simp only [suppBox, Set.mem_pi, mem_univ, forall_const, not_forall] at hy
  obtain ⟨l, hl⟩ := hy
  exact Finset.prod_eq_zero (Finset.mem_univ l) (image_eq_zero_of_notMem_tsupport hl)

include hij in
theorem integrable_densInt [MomentScales d] (hS : IsSepDensity hd k S) (hc : ∀ l, Continuous (h l))
    (hs : ∀ l, SupportedIn N (h l))
    (hdis : Pairwise fun a b => Disjoint (tsupport (h a)) (tsupport (h b))) (θ : ℝ) :
    Integrable fun y => S (slotRot hij θ y) * ∏ l, h l (y l) := by
  have hK := isCompact_suppBox (h := h) hs
  have hcont : ContinuousOn (fun y => S (slotRot hij θ y) * ∏ l, h l (y l)) (suppBox h) := by
    refine ContinuousOn.mul ?_ (continuous_finsetProd _ fun l _ =>
      (hc l).comp (continuous_apply l)).continuousOn
    refine hS.1.comp ((continuous_slotRot_joint hij).comp
      (continuous_const.prodMk continuous_id)).continuousOn fun y hy => ?_
    exact slotRot_mem_sepSet hij θ (suppBox_subset hdis hy)
  refine (hcont.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun y hy => ?_
  simp [prod_eq_zero_of_not_mem_suppBox hy]

include hij in
theorem continuous_densInt [MomentScales d] (hS : IsSepDensity hd k S) (hc : ∀ l, Continuous (h l))
    (hs : ∀ l, SupportedIn N (h l))
    (hdis : Pairwise fun a b => Disjoint (tsupport (h a)) (tsupport (h b))) :
    Continuous (densInt S hij h) := by
  have hK := isCompact_suppBox (h := h) hs
  set F : ℝ × (Fin k → Fin d → ℝ) → ℝ := fun p => S (slotRot hij p.1 p.2) * ∏ l, h l (p.2 l)
  have hL : IsCompact (Icc 0 (2 * Real.pi) ×ˢ suppBox h) := isCompact_Icc.prod hK
  have hFc : ContinuousOn F (Icc 0 (2 * Real.pi) ×ˢ suppBox h) := by
    refine ContinuousOn.mul ?_ (continuous_finsetProd _ fun l _ =>
      (hc l).comp ((continuous_apply l).comp continuous_snd)).continuousOn
    refine hS.1.comp (continuous_slotRot_joint hij).continuousOn fun p hp => ?_
    exact slotRot_mem_sepSet hij p.1 (suppBox_subset hdis hp.2)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hFc
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbd : ∀ θ, ∀ y, ‖S (slotRot hij θ y) * ∏ l, h l (y l)‖ ≤ (suppBox h).indicator (fun _ => C) y := by
    intro θ y
    by_cases hy : y ∈ suppBox h
    · rw [indicator_of_mem hy]
      have hθ := toIcoMod_mem_Ico hT 0 θ
      rw [zero_add] at hθ
      have e : slotRot hij θ y = slotRot hij (toIcoMod hT 0 θ) y := by
        have hx : toIcoMod hT 0 θ + toIcoDiv hT 0 θ • (2 * Real.pi) = θ :=
          toIcoMod_add_toIcoDiv_zsmul hT 0 θ
        conv_lhs => rw [← hx]
        exact congrFun (((slotRot_periodic (k := k) hij).zsmul _) _) y
      rw [e]
      exact hC (toIcoMod hT 0 θ, y) ⟨Ico_subset_Icc_self hθ, hy⟩
    · rw [indicator_of_notMem hy, prod_eq_zero_of_not_mem_suppBox hy, mul_zero, norm_zero]
  refine continuous_of_dominated (fun θ => (integrable_densInt hij hS hc hs hdis θ).aestronglyMeasurable)
    (fun θ => Eventually.of_forall (hbd θ)) ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
      hK.measurableSet) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ suppBox h
  · refine Continuous.mul ?_ continuous_const
    exact hS.1.comp_continuous ((continuous_slotRot_joint hij).comp
      (continuous_id.prodMk continuous_const)) fun θ => slotRot_mem_sepSet hij θ (suppBox_subset hdis hy)
  · simp only [prod_eq_zero_of_not_mem_suppBox hy, mul_zero]
    exact continuous_const

end densInt

/-- **Even orders, moment form** (rung E4b): the band shift identity of the separated density on
`𝒞_k` (step `a = 1`, every `θ`) gives `BandSep` of the limit moments. -/
theorem bandSep_of_density [MomentScales d] {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) {i j : Fin d} (hij : i ≠ j)
    (hshift : ∀ θ : ℝ, ∀ x ∈ sepSet d k, S (slotRot hij (θ + 3 * 1) x) -
      shiftCoeff 1 * S (slotRot hij (θ + 2 * 1) x) + shiftCoeff 1 * S (slotRot hij (θ + 1) x) -
        S (slotRot hij θ x) = 0) :
    BandSep (isingMoment hd) (coordRot hij) k := by
  intro N h hN hc hs hdis
  set C := coordRot hij
  set g : ℝ → ℂ := fun θ => ((densInt S hij h θ : ℝ) : ℂ) with hg
  have hgc : Continuous g := continuous_ofReal.comp (continuous_densInt hij hS hc hs hdis)
  have hgp : ∀ x, g (x + 2 * Real.pi) = g x := fun x => by
    simp only [hg, densInt]
    rw [show (fun y => S (slotRot hij (x + 2 * Real.pi) y) * ∏ l, h l (y l)) =
      fun y => S (slotRot hij x y) * ∏ l, h l (y l) from funext fun y => by
        have : slotRot hij (x + 2 * Real.pi) y = slotRot hij x y :=
          congrFun ((slotRot_periodic (k := k) hij) x) y
        rw [this]]
  have hI := integrable_densInt hij hS hc hs hdis
  have hreal : ∀ θ, densInt S hij h (θ + 3 * 1) - shiftCoeff 1 * densInt S hij h (θ + 2 * 1) +
      shiftCoeff 1 * densInt S hij h (θ + 1) - densInt S hij h θ = 0 := by
    intro θ
    simp only [densInt]
    have hcomb : ∫ y, (S (slotRot hij (θ + 3 * 1) y) * ∏ l, h l (y l) -
        shiftCoeff 1 * (S (slotRot hij (θ + 2 * 1) y) * ∏ l, h l (y l)) +
        shiftCoeff 1 * (S (slotRot hij (θ + 1) y) * ∏ l, h l (y l)) -
        S (slotRot hij θ y) * ∏ l, h l (y l)) =
        (∫ y, S (slotRot hij (θ + 3 * 1) y) * ∏ l, h l (y l)) -
        shiftCoeff 1 * (∫ y, S (slotRot hij (θ + 2 * 1) y) * ∏ l, h l (y l)) +
        shiftCoeff 1 * (∫ y, S (slotRot hij (θ + 1) y) * ∏ l, h l (y l)) -
        ∫ y, S (slotRot hij θ y) * ∏ l, h l (y l) := by
      rw [integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul]
      all_goals first
        | exact hI _
        | exact (hI _).const_mul _
        | exact (hI _).sub ((hI _).const_mul _)
        | exact ((hI _).sub ((hI _).const_mul _)).add ((hI _).const_mul _)
    rw [← hcomb]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    by_cases hy : y ∈ sepSet d k
    · have := hshift θ y hy
      linear_combination (∏ l, h l (y l)) * this
    · have := prod_eq_zero_of_not_mem_sepSet hdis hy
      simp [this]
  have hgs : ∀ θ : ℝ, g (θ + 3 * 1) - (shiftCoeff 1 : ℂ) * g (θ + 2 * 1) +
      (shiftCoeff 1 : ℂ) * g (θ + 1) - g θ = 0 := fun θ => by
    simp only [hg]
    exact_mod_cast hreal θ
  obtain ⟨c0, c4, cm4, hb⟩ := band_of_shift hgc hgp hgs
  refine ⟨c0, cm4, c4, fun θ => ?_⟩
  have hsθ : ∀ l, SupportedIn (((2 * N : ℕ) : ℕ) : ℝ) (h l ∘ C.rot θ) := fun l z hz m => by
    have := C.bound θ z N (hs l _ hz) m
    push_cast; exact this
  have hdisθ : Pairwise fun a b => Disjoint (tsupport (h a ∘ C.rot θ)) (tsupport (h b ∘ C.rot θ)) :=
    fun a b hab => by
      show Disjoint (tsupport (h a ∘ C.rot θ)) (tsupport (h b ∘ C.rot θ))
      rw [C.tsupport_comp, C.tsupport_comp]; exact (hdis hab).preimage _
  obtain ⟨δ, hδ, hsep⟩ := exists_sepProdTest (fun l => (hc l).comp (C.continuous_rot θ)) hsθ hdisθ
  rw [hS.2 δ hδ (fun _ => 2 * N) (fun _ => by omega) _ hsep hsθ]
  have key : ∫ x, S x * ∏ l, (h l ∘ C.rot θ) (x l) = densInt S hij h (-θ) := by
    have hpt : ∀ x : Fin k → Fin d → ℝ, S x * ∏ l, (h l ∘ C.rot θ) (x l) =
        (fun y => S (slotRot hij (-θ) y) * ∏ l, h l (y l)) (slotRot hij θ x) := by
      intro x
      simp only [slotRot_add, neg_add_cancel, slotRot_zero]
      rfl
    simp_rw [hpt]
    exact (slotRot_measurePreserving hij θ).integral_comp (slotRot_measurableEmbedding hij θ)
      (fun y => S (slotRot hij (-θ) y) * ∏ l, h l (y l))
  rw [key]
  have := hb (-θ)
  simp only [hg] at this
  rw [this]
  have e1 : 4 * I * ((-θ : ℝ) : ℂ) = -4 * I * θ := by push_cast; ring
  have e2 : -4 * I * ((-θ : ℝ) : ℂ) = 4 * I * θ := by push_cast; ring
  rw [e1, e2]
  ring

/-! ## Wiring: invariance on an open set ⇒ moments (E4c) -/

/-- The chart rotation `rot θ = planeRot (-θ)` as a continuous linear map. -/
noncomputable def rotCLM {i j : Fin d} (θ : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (planeMat i j (-θ)))

theorem diagCLM_rotCLM {i j : Fin d} (hij : i ≠ j) (θ : ℝ) (x : Fin k → Fin d → ℝ) :
    diagCLM (rotCLM (i := i) (j := j) θ) x = slotRot hij θ x := by
  funext l
  simp only [diagCLM_apply, rotCLM, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    planeMat_mulVec]
  rfl

theorem rotCLM_injective {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    Function.Injective (rotCLM (i := i) (j := j) θ) := by
  intro a b hab
  have e : ∀ z, rotCLM (i := i) (j := j) θ z = (coordRot hij).rot θ z := fun z => by
    simp only [rotCLM, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, planeMat_mulVec]
    rfl
  rw [e, e] at hab
  exact ((coordRot hij).homeo θ).injective hab

/-- **Odd orders, from an open set**: if the analytic separated density is invariant under every
rotation of the plane `(i, j)` on a nonempty open `U ⊆ 𝒞_k`, the limit moments are
`RotInvariantSep`. -/
theorem rotInvariantSep_of_open [MomentScales d]
    (hd2 : 2 ≤ d) {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (han : AnalyticOnNhd ℝ S (sepSet d k)) {i j : Fin d} (hij : i ≠ j)
    {U : Set (Fin k → Fin d → ℝ)} (hU : IsOpen U) (hU0 : U.Nonempty) (hUs : U ⊆ sepSet d k)
    (hinv : ∀ θ : ℝ, ∀ x ∈ U, S (slotRot hij θ x) = S x) :
    RotInvariantSep (isingMoment hd) (coordRot hij).rot k := by
  refine rotInvariantSep_of_density hS hij fun θ x hx => ?_
  have := rotInv_of_analytic hd2 han (rotCLM_injective hij θ) hU hU0 hUs
    (fun y hy => by rw [diagCLM_rotCLM hij]; exact hinv θ y hy) x hx
  rwa [diagCLM_rotCLM hij] at this

/-- The band form at frequencies `0, ±4` satisfies the shift identity. -/
theorem shift_of_band (c0 c4 cm4 : ℂ) (θ a : ℝ) :
    let f : ℝ → ℂ := fun t => c0 + c4 * exp (4 * I * t) + cm4 * exp (-4 * I * t)
    f (θ + 3 * a) - (shiftCoeff a : ℂ) * f (θ + 2 * a) + (shiftCoeff a : ℂ) * f (θ + a) - f θ = 0 := by
  intro f
  have h4 := shift_factor 4 a
  have hm4 := shift_factor (-4) a
  have z4 : (exp ((4 : ℤ) * a * I) - 1) * (exp ((4 : ℤ) * a * I) - exp (4 * a * I)) *
      (exp ((4 : ℤ) * a * I) - exp (-(4 * a * I))) = 0 := by
    push_cast; ring
  have zm4 : (exp ((-4 : ℤ) * a * I) - 1) * (exp ((-4 : ℤ) * a * I) - exp (4 * a * I)) *
      (exp ((-4 : ℤ) * a * I) - exp (-(4 * a * I))) = 0 := by
    push_cast
    have : (-4 : ℂ) * a * I = -(4 * a * I) := by ring
    rw [this]; ring
  rw [z4] at h4
  rw [zm4] at hm4
  simp only [f]
  have e3 : ∀ n : ℂ, exp (n * I * ((θ + 3 * a : ℝ) : ℂ)) = exp (n * I * θ) * exp (3 * (n * a * I)) := by
    intro n; rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : ∀ n : ℂ, exp (n * I * ((θ + 2 * a : ℝ) : ℂ)) = exp (n * I * θ) * exp (2 * (n * a * I)) := by
    intro n; rw [← Complex.exp_add]; push_cast; ring_nf
  have e1 : ∀ n : ℂ, exp (n * I * ((θ + a : ℝ) : ℂ)) = exp (n * I * θ) * exp (n * a * I) := by
    intro n; rw [← Complex.exp_add]; push_cast; ring_nf
  rw [e3, e3, e2, e2, e1, e1]
  push_cast at h4 hm4
  have hm4' : exp (3 * (-4 * (a : ℂ) * I)) - (shiftCoeff a : ℂ) * exp (2 * (-4 * a * I)) +
      (shiftCoeff a : ℂ) * exp (-4 * a * I) - 1 = 0 := hm4
  linear_combination (c4 * exp (4 * I * θ)) * h4 + (cm4 * exp (-4 * I * θ)) * hm4'

/-- **Even orders, from an open set**: if on a nonempty open `U ⊆ 𝒞_k` the rotated analytic
density has only the angular frequencies `0, ±4`, the limit moments have band form. -/
theorem bandSep_of_open [MomentScales d] (hd2 : 2 ≤ d) {hd : 2 < d} {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd k S) (han : AnalyticOnNhd ℝ S (sepSet d k)) {i j : Fin d} (hij : i ≠ j)
    {U : Set (Fin k → Fin d → ℝ)} (hU : IsOpen U) (hU0 : U.Nonempty) (hUs : U ⊆ sepSet d k)
    (hband : ∀ x ∈ U, ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ,
      ((S (slotRot hij θ x) : ℝ) : ℂ) = c0 + c4 * exp (4 * I * θ) + cm4 * exp (-4 * I * θ)) :
    BandSep (isingMoment hd) (coordRot hij) k := by
  refine bandSep_of_density hS hij fun θ x hx => ?_
  have key := bandShift_of_analytic hd2 han (fun t => rotCLM (i := i) (j := j) t)
    (fun t => rotCLM_injective hij t) θ 1 hU hU0 hUs (fun y hy => by
      simp only [diagCLM_rotCLM hij]
      obtain ⟨c0, c4, cm4, hb⟩ := hband y hy
      have := shift_of_band c0 c4 cm4 θ 1
      simp only at this
      rw [← hb, ← hb, ← hb, ← hb] at this
      exact_mod_cast this) x hx
  simpa only [diagCLM_rotCLM hij] using key

end StatMech.Ising.Scaling.SepExtension
