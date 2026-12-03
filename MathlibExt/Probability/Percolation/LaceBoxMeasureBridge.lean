/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HighDimPercolationUncond
public import MathlibExt.Probability.Configuration.CylinderDeriv

/-!
# Lace expansion, part G1: the box measure is the `ℤ^d` product measure

Packet P37-G1 of the nearest-neighbour route to mean-field percolation in high dimension.
The lace expansion of P37-B (`LaceExpansionIdentity.lean`) works on a finite site set `V` with
independent bonds of probabilities `q : Sym2 V → ℝ`, as finite sums `lei_E q f`. P37-E places it
on the box `Λ_n` with `q = lbc_boxQ d n p` (`p` on nearest-neighbour bonds, `0` elsewhere). This
file identifies that finite model with Bernoulli bond percolation on `ℤ^d`.

The projection `lbm_proj d n ω` reads a `ℤ^d` configuration `ω` on the nearest-neighbour bonds of
`Λ_n` and closes every other pair of box sites. Then for `0 ≤ p ≤ 1` and every `f`,
`lei_E (lbc_boxQ d n p) f = ∫ f (lbm_proj d n ω) dℙ_p(ω)`.

## Main definitions

* `lbm_F d n`: the nearest-neighbour bonds of `Λ_n`, as a finite set of `ℤ^d` bonds.
* `lbm_proj d n`: the box configuration read off a `ℤ^d` configuration.

## Main results

* `lbm_lei_E_eq_integral`: the bridge `lei_E (lbc_boxQ d n p) f = ∫ f ∘ lbm_proj d n dℙ_p`.
* `lbm_lei_P_eq`: `lei_P (lbc_boxQ d n p) P = ℙ_p(P ∘ lbm_proj d n)`.
* `lbm_lei_conn_imp`: an open path in the projected box configuration is an open path in `ℤ^d`.
* `lbm_boxTauLe`: P37-E3's named `Prop` `lzd_BoxTauLe d` holds for every `d`.
* `lbm_highDimPercolation`: the P37-F capstone with `lzd_BoxTauLe` removed from its hypotheses.

## Notes

* Bonds of `lbc_boxQ` off the nearest-neighbour graph have probability `0`, so a box
  configuration of positive weight has them closed; the projection closes them too, and the
  bridge is an identity of finite sums after `integral_restrict_infinitePi`.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The projection -/

open Classical in
/-- The nearest-neighbour bonds of `Λ_n`, as bonds of the box. -/
def lbm_bonds (d n : ℕ) : Finset (Sym2 (lbc_Box d n)) :=
  univ.filter (· ∈ (lbc_boxGraph d n).edgeSet)

/-- The nearest-neighbour bonds of `Λ_n`, as a finite set of `ℤ^d` bonds. -/
def lbm_F (d n : ℕ) : Finset (Sym2 (Site d)) := (lbm_bonds d n).image (Sym2.map Subtype.val)

open Classical in
/-- The box configuration read off `ω`: a nearest-neighbour bond of `Λ_n` is open when it is open
in `ω`; every other pair of box sites is closed. -/
def lbm_proj (d n : ℕ) (ω : ConfigSpace (Sym2 (Site d))) : LeiCfg (lbc_Box d n) :=
  fun e => if e ∈ (lbc_boxGraph d n).edgeSet then ω (e.map Subtype.val) else false

/-- A configuration on `lbm_F d n` extended by closed bonds to all of `ℤ^d`. -/
def lbm_ext (d n : ℕ) (ζ : ConfigSpace ↥(lbm_F d n)) : ConfigSpace (Sym2 (Site d)) :=
  fun e => if h : e ∈ lbm_F d n then ζ ⟨e, h⟩ else false

/-- The box configuration of a configuration on `lbm_F d n`. -/
def lbm_lift (d n : ℕ) (ζ : ConfigSpace ↥(lbm_F d n)) : LeiCfg (lbc_Box d n) :=
  lbm_proj d n (lbm_ext d n ζ)

theorem lbm_map_injective (d n : ℕ) :
    Function.Injective (Sym2.map (Subtype.val : lbc_Box d n → Site d)) :=
  Sym2.map.injective Subtype.val_injective

open Classical in
theorem lbm_map_mem_F {n : ℕ} {e : Sym2 (lbc_Box d n)} (he : e ∈ (lbc_boxGraph d n).edgeSet) :
    e.map Subtype.val ∈ lbm_F d n :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he⟩)

theorem lbm_proj_eq_lift (n : ℕ) (ω : ConfigSpace (Sym2 (Site d))) :
    lbm_proj d n ω = lbm_lift d n ((lbm_F d n).restrict ω) := by
  funext e
  unfold lbm_lift lbm_proj lbm_ext
  split_ifs with he h
  · rfl
  · exact absurd (lbm_map_mem_F he) h
  · rfl

open Classical in
theorem lbm_lift_injective (n : ℕ) : Function.Injective (lbm_lift d n) := by
  intro ζ ζ' h
  funext ⟨e', he'⟩
  obtain ⟨e, hb, rfl⟩ := mem_image.mp he'
  have hb' : e ∈ (lbc_boxGraph d n).edgeSet := (mem_filter.mp hb).2
  have := congrFun h e
  simpa [lbm_lift, lbm_proj, lbm_ext, hb', he'] using this

/-! ## B. Weights -/

theorem lbm_boxQ_of_mem {n : ℕ} {p : ℝ} {e : Sym2 (lbc_Box d n)}
    (he : e ∈ (lbc_boxGraph d n).edgeSet) : lbc_boxQ d n p e = p := by
  simp [lbc_boxQ, lei_graphQ, he]

theorem lbm_boxQ_of_not_mem {n : ℕ} {p : ℝ} {e : Sym2 (lbc_Box d n)}
    (he : e ∉ (lbc_boxGraph d n).edgeSet) : lbc_boxQ d n p e = 0 := by
  simp [lbc_boxQ, lei_graphQ, he]

/-- The weight of a lifted configuration is its Bernoulli weight on `lbm_F d n`. -/
theorem lbm_wt_lift (n : ℕ) (p : ℝ) (ζ : ConfigSpace ↥(lbm_F d n)) :
    lei_wt (lbc_boxQ d n p) (lbm_lift d n ζ) = configWeight p ζ := by
  classical
  have hterm : ∀ e : Sym2 (lbc_Box d n),
      (if lbm_lift d n ζ e then lbc_boxQ d n p e else 1 - lbc_boxQ d n p e) =
        if e ∈ (lbc_boxGraph d n).edgeSet then
          (if lbm_ext d n ζ (e.map Subtype.val) then p else 1 - p) else 1 := by
    intro e
    by_cases he : e ∈ (lbc_boxGraph d n).edgeSet
    · simp [lbm_lift, lbm_proj, he, lbm_boxQ_of_mem he]
    · simp [lbm_lift, lbm_proj, he, lbm_boxQ_of_not_mem he]
  unfold lei_wt configWeight edgeWeight
  rw [Finset.prod_congr rfl fun e _ => hterm e, ← Finset.prod_filter]
  change ∏ e ∈ lbm_bonds d n, _ = _
  have hR : (∏ e : ↥(lbm_F d n), (if ζ e then p else 1 - p)) =
      ∏ e' ∈ lbm_F d n, (if lbm_ext d n ζ e' then p else 1 - p) := by
    rw [← Finset.prod_coe_sort (lbm_F d n)]
    exact Finset.prod_congr rfl fun e _ => by simp [lbm_ext, e.2]
  rw [hR, lbm_F, Finset.prod_image fun x _ y _ hxy => lbm_map_injective d n hxy]

/-- A box configuration of nonzero weight closes every bond off the nearest-neighbour graph. -/
theorem lbm_closed_of_wt_ne_zero {n : ℕ} {p : ℝ} {η : LeiCfg (lbc_Box d n)}
    (hη : lei_wt (lbc_boxQ d n p) η ≠ 0) {e : Sym2 (lbc_Box d n)}
    (he : e ∉ (lbc_boxGraph d n).edgeSet) : η e = false := by
  by_contra h
  apply hη
  refine Finset.prod_eq_zero (mem_univ e) ?_
  simp [Bool.not_eq_false] at h
  simp [h, lbm_boxQ_of_not_mem he]

/-- A box configuration of nonzero weight is a lift. -/
theorem lbm_mem_range_of_wt_ne_zero {n : ℕ} {p : ℝ} {η : LeiCfg (lbc_Box d n)}
    (hη : lei_wt (lbc_boxQ d n p) η ≠ 0) : ∃ ζ, lbm_lift d n ζ = η := by
  classical
  let ω : ConfigSpace (Sym2 (Site d)) := fun e' =>
    decide (∃ e : Sym2 (lbc_Box d n), e.map Subtype.val = e' ∧ η e = true)
  refine ⟨(lbm_F d n).restrict ω, ?_⟩
  rw [← lbm_proj_eq_lift]
  funext e
  unfold lbm_proj
  split_ifs with he
  · change decide (∃ e₀ : Sym2 (lbc_Box d n), e₀.map Subtype.val = e.map Subtype.val ∧
      η e₀ = true) = η e
    cases hηe : η e
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro e₀ h₀ h₁
      rw [lbm_map_injective d n h₀] at h₁
      simp [hηe] at h₁
    · simp only [decide_eq_true_eq]
      exact ⟨e, rfl, hηe⟩
  · exact (lbm_closed_of_wt_ne_zero hη he).symm

/-- **The finite-sum form of the bridge.** -/
theorem lbm_lei_E_eq_sum (n : ℕ) (p : ℝ) (f : LeiCfg (lbc_Box d n) → ℝ) :
    lei_E (lbc_boxQ d n p) f =
      ∑ ζ : ConfigSpace ↥(lbm_F d n), configWeight p ζ * f (lbm_lift d n ζ) := by
  unfold lei_E
  rw [← Finset.sum_subset (subset_univ (univ.image (lbm_lift d n))), Finset.sum_image]
  · exact Finset.sum_congr rfl fun ζ _ => by rw [lbm_wt_lift]
  · exact fun x _ y _ h => lbm_lift_injective n h
  · intro η _ hη
    by_contra h
    have hw : lei_wt (lbc_boxQ d n p) η ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    obtain ⟨ζ, rfl⟩ := lbm_mem_range_of_wt_ne_zero hw
    exact hη (mem_image_of_mem _ (mem_univ ζ))

/-! ## C. The bridge -/

/-- **The bridge.** For `0 ≤ p ≤ 1`, the finite-volume expectation `lei_E (lbc_boxQ d n p) f` is
the expectation of `f ∘ lbm_proj d n` under Bernoulli bond percolation on `ℤ^d`. -/
theorem lbm_lei_E_eq_integral (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p.toNNReal ≤ 1)
    (f : LeiCfg (lbc_Box d n) → ℝ) :
    lei_E (lbc_boxQ d n p) f =
      ∫ ω, f (lbm_proj d n ω) ∂bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1 := by
  have hcongr : (fun ω => f (lbm_proj d n ω)) =
      fun ω => (fun ζ => f (lbm_lift d n ζ)) ((lbm_F d n).restrict ω) := by
    funext ω; rw [lbm_proj_eq_lift]
  have hint := integral_restrict_infinitePi (μ := fun _ : Sym2 (Site d) =>
    bernoulliMeasure p.toNNReal hp1) (s := lbm_F d n) (f := fun ζ => f (lbm_lift d n ζ))
    (Integrable.of_finite).aestronglyMeasurable
  rw [hcongr]
  unfold bernoulliProductMeasure
  rw [hint, ← Measure.infinitePi_eq_pi, integral_fintype Integrable.of_finite,
    lbm_lei_E_eq_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have h := realSingleton_eq_configWeight (E := ↥(lbm_F d n)) p.toNNReal hp1 ζ
  unfold bernoulliProductMeasure at h
  rw [smul_eq_mul, h, Real.coe_toNNReal p hp0]

/-- The projection is measurable. -/
theorem lbm_measurable_proj (n : ℕ) : Measurable (lbm_proj d n) := by
  have h : lbm_proj d n = lbm_lift d n ∘ (lbm_F d n).restrict := by
    funext ω; exact lbm_proj_eq_lift n ω
  rw [h]
  exact (measurable_of_finite _).comp (Finset.measurable_restrict _)

/-- **The bridge for events.** -/
theorem lbm_lei_P_eq (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p.toNNReal ≤ 1)
    (P : LeiCfg (lbc_Box d n) → Prop) :
    lei_P (lbc_boxQ d n p) P =
      (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp1).real
        {ω | P (lbm_proj d n ω)} := by
  have hs : MeasurableSet {ω | P (lbm_proj d n ω)} :=
    (lbm_measurable_proj n) (Set.toFinite {η | P η}).measurableSet
  unfold lei_P
  rw [lbm_lei_E_eq_integral n hp0 hp1, ← integral_indicator_one hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases h : P (lbm_proj d n ω)
  · simp [lei_ind, h]
  · simp [lei_ind, h]

/-! ## D. `lzd_BoxTauLe` -/

/-- An open path in the projected box configuration is an open path in `ℤ^d`. -/
theorem lbm_lei_conn_imp {n : ℕ} {ω : ConfigSpace (Sym2 (Site d))} {a b : lbc_Box d n}
    (h : lei_conn (lbm_proj d n ω) a b) : Connected d ω a.1 b.1 := by
  induction h with
  | refl => exact connected_refl ω _
  | tail _ hst ih =>
    rename_i c c'
    obtain ⟨-, -, -, hω⟩ := hst
    unfold lbm_proj at hω
    split_ifs at hω with he
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [openSubgraph_adj]
    refine ⟨?_, by simpa using hω⟩
    simpa [lbc_boxGraph] using he

/-- **P37-E3's `lzd_BoxTauLe d` holds**: the box connection probability `lei_tau` is at most
`τ_p(a, b) = ℙ_p(a ↔ b)` on `ℤ^d`, for every `d`, `n`, `0 ≤ p ≤ 1` and box sites `a`, `b`. -/
theorem lbm_boxTauLe (d : ℕ) : lzd_BoxTauLe d := by
  intro n p hp0 hp1 a b
  have hp' : p.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
  unfold lei_tau
  rw [lbm_lei_P_eq n hp0 hp', tri_conn_of_le_one hp1]
  exact measureReal_mono fun ω hω => lbm_lei_conn_imp hω

/-! ## E. The capstone without `lzd_BoxTauLe` -/

/-- **The three lace `Prop`s still open after P37-G1** at dimension `d`. -/
def lbm_LaceProps (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_ZdDiagramSums d K A

theorem lbm_laceProps (d : ℕ) {K A : ℝ} (h : lbm_LaceProps d K A) : hdp_LaceProps d K A :=
  ⟨h.1, h.2.1, lbm_boxTauLe d, h.2.2⟩

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from
the three remaining lace `Prop`s** (P37-F's `hdp_highDimPercolation` with `lzd_BoxTauLe`
discharged). -/
theorem lbm_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbm_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  hdp_highDimPercolation hK hA fun d hd => lbm_laceProps d (h d hd)

end StatMech.Percolation
