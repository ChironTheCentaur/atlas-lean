/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedField
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily

/-!
# Supported Density of the Concrete Test Family, and a Refutation of Box Density

The smeared fields of the strip-vector bounds (Z. Qiu, arXiv:2612.26587, `angle.tex`,
`sec:odd`) are built on the limit law of a countable test family. The family that carries the
translation symmetries (`suppFamily`, `measurePreserving_suppσ`) has every test supported in its
box. This file settles which density hypothesis such a family can meet.

* `not_isBoxDense_of_supportedIn`: **no family of box-supported tests is box-dense** for any chart
  mirror. A continuous test supported in `[-A, A]^d` vanishes on the cube boundary, while
  `IsBoxDense` asks it to match `halfCut 1 (L z)`, which is `1` at the boundary point `normal`.
  So `IsBoxDense` is unsatisfiable for `suppFamily base`, whatever the base.
* `isSuppDense_suppPoly`: **the polynomial supported family is supported-dense** for every chart
  mirror: every continuous `g` supported in `[-A, A]^d ∩ {L ≥ 0}` is a uniform limit on all of
  `ℝ^d` of family tests `P(z) · halfCut m (L z) · edgeCut A m z` of box `A`, supported in the box
  and in the half (Stone–Weierstrass for `P`, and `g` vanishes on the mirror and on the cube
  boundary, so the two cutoffs cost at most `ε/2`).
* `IsSuppDense.of_tests_subset`: supported density passes to any family containing the tests
  (with their boxes), e.g. the signed-sum family `suppFamily (sumBase base)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawL4

open Filter Topology Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law
open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Continuous tests vanish on the boundary of their support cube -/

/-- A continuous function vanishing at `z + t v` for every `t > 0` vanishes at `z`. -/
theorem eq_zero_of_forall_pos_smul {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {z v : Fin d → ℝ} (h : ∀ t : ℝ, 0 < t → f (z + t • v) = 0) : f z = 0 := by
  have hc : Continuous fun t : ℝ => f (z + t • v) :=
    hf.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hlim : Tendsto (fun t : ℝ => f (z + t • v)) (𝓝[>] 0) (𝓝 (f z)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h0 : Tendsto (fun t : ℝ => f (z + t • v)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h t ht).symm)
  exact tendsto_nhds_unique hlim h0

/-- **A continuous test supported in `[-A, A]^d` vanishes where a coordinate reaches `A`.** -/
theorem eq_zero_of_supportedIn_of_le_abs {A : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hs : SupportedIn A f) {z : Fin d → ℝ} {i : Fin d} (hz : A ≤ |z i|) : f z = 0 := by
  set s : ℝ := if 0 ≤ z i then 1 else -1
  refine eq_zero_of_forall_pos_smul hf (v := Pi.single i s) fun t ht => ?_
  by_contra hne
  have h1 := hs _ hne i
  have h2 : |(z + t • (Pi.single i s : Fin d → ℝ)) i| = |z i| + t := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, s]
    split_ifs with h0
    · rw [mul_one, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    · push Not at h0
      rw [mul_neg_one, abs_of_neg h0, abs_of_neg (by linarith)]; ring
  rw [h2] at h1
  linarith

/-- A continuous test supported in `[-A, A]^d` is nonzero only strictly inside the cube. -/
theorem norm_lt_of_supportedIn {A : ℕ} (hA : 1 ≤ A) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hs : SupportedIn (A : ℝ) f) {z : Fin d → ℝ} (hz : f z ≠ 0) : ‖z‖ < A := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  refine (pi_norm_lt_iff hA0).2 fun i => ?_
  rw [Real.norm_eq_abs]
  by_contra h
  exact hz (eq_zero_of_supportedIn_of_le_abs hf hs (not_lt.1 h))

/-! ## No supported family is box-dense -/

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.exists_normal_eq (c : ChartMirror d) :
    ∃ i, c.normal = Pi.single i 1 := by
  cases c with
  | coord i => exact ⟨i, rfl⟩
  | diag i j _ => exact ⟨i, rfl⟩

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_normal (c : ChartMirror d) :
    c.real.L c.normal = 1 := by
  cases c with
  | coord i =>
    change (Pi.single i (1 : ℝ) : Fin d → ℝ) i = 1
    simp
  | diag i j hij =>
    change (Pi.single i (1 : ℝ) : Fin d → ℝ) i - (Pi.single i (1 : ℝ) : Fin d → ℝ) j = 1
    simp [Ne.symm hij]

/-- **Refutation of box density for supported families.** If every test of `T` is supported in
its box (as for every `suppFamily base`), then `T` is not box-dense for any chart mirror: the
target `halfCut 1 (L z)` equals `1` at the boundary point `normal` of `[-1, 1]^d`, where every
box-`1` test vanishes. -/
theorem not_isBoxDense_of_supportedIn {T : TestFamily d}
    (hsupp : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) (c : ChartMirror d) :
    ¬ T.IsBoxDense c.real := by
  intro hT
  obtain ⟨i, hi⟩ := c.exists_normal_eq
  have hg : Continuous fun z => halfCut 1 (c.real.L z) :=
    (continuous_halfCut 1).comp c.continuous_L
  have hgs : ∀ z, halfCut 1 (c.real.L z) ≠ 0 → 0 ≤ c.real.L z := fun z hz => by
    by_contra h
    exact hz (halfCut_of_nonpos 1 (not_le.1 h).le)
  obtain ⟨j, hjA, -, hj⟩ := hT 1 le_rfl _ hg hgs (1 / 2) (by norm_num)
  have hmem : c.normal ∈ Law.cube d 1 := fun k => by
    rw [hi]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hzero : T.f j c.normal = 0 := by
    refine eq_zero_of_supportedIn_of_le_abs (i := i) (T.cont j) (hsupp j) ?_
    rw [hjA, hi]; simp
  have hone : halfCut 1 (c.real.L c.normal) = 1 :=
    halfCut_of_one_le (by rw [c.L_normal]; simp)
  have := hj _ hmem
  rw [hzero, hone] at this
  norm_num at this

/-- In particular the supported family of any base is not box-dense. -/
theorem not_isBoxDense_suppFamily {B : Type*} [Countable B] (base : B → SuppBase d)
    (c : ChartMirror d) : ¬ (suppFamily base).IsBoxDense c.real :=
  not_isBoxDense_of_supportedIn (suppFamily_supportedIn base) c

/-! ## The polynomial supported family is supported-dense -/

theorem edgeCut_nonneg (A m : ℕ) (z : Fin d → ℝ) : 0 ≤ edgeCut A m z :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

theorem edgeCut_le_one (A m : ℕ) (z : Fin d → ℝ) : edgeCut A m z ≤ 1 := min_le_left _ _

theorem edgeCut_of_one_le {A m : ℕ} {z : Fin d → ℝ} (h : 1 ≤ (m : ℝ) * ((A : ℝ) - ‖z‖)) :
    edgeCut A m z = 1 := by
  have h0 : 0 ≤ (A : ℝ) - ‖z‖ := by
    by_contra hc
    have : (m : ℝ) * ((A : ℝ) - ‖z‖) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith)
    linarith
  simp only [edgeCut, max_eq_right h0]
  exact min_eq_left h

/-- **The polynomial supported family is supported-dense for every chart mirror.** -/
theorem isSuppDense_suppPoly (c : ChartMirror d) :
    IsSuppDense (suppFamily (suppPolyBase (d := d))) c.real := by
  intro A hA g hg hs hsupp ε hε
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  -- where `|g| ≥ ε/2` on the cube, both `L` and `A - ‖z‖` are bounded below
  set C : Set (Fin d → ℝ) := Law.cube d A ∩ {z | ε / 2 ≤ |g z|} with hC
  have hCc : IsCompact C :=
    (Law.isCompact_cube A).inter_right (isClosed_le continuous_const hg.abs)
  have hgC : ∀ z ∈ C, g z ≠ 0 := fun z hz h => by
    have h2 := hz.2
    simp only [Set.mem_ofPred_eq, h, abs_zero] at h2
    linarith
  set φ : (Fin d → ℝ) → ℝ := fun z => min (c.real.L z) ((A : ℝ) - ‖z‖)
  have hφc : Continuous φ := c.continuous_L.min (continuous_const.sub continuous_norm)
  have hpos : ∀ z ∈ C, 0 < φ z := fun z hz => by
    refine lt_min ?_ ?_
    · by_contra hle
      exact hgC z hz (eq_zero_of_L_nonpos c hg hs (not_lt.1 hle))
    · linarith [norm_lt_of_supportedIn hA hg hsupp (hgC z hz)]
  obtain ⟨μ, hμ, hμC⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ C, μ ≤ φ z := by
    rcases C.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun z hz => by rw [hE] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hCc.exists_isMinOn hne hφc.continuousOn
      exact ⟨φ z₀, hpos z₀ hz₀, fun z hz => hmin hz⟩
  set m : ℕ := ⌈1 / μ⌉₊
  have hm1 : ∀ t : ℝ, μ ≤ t → 1 ≤ (m : ℝ) * t := fun t ht => by
    have hc1 : 1 / μ ≤ m := Nat.le_ceil _
    calc (1 : ℝ) = (1 / μ) * μ := by field_simp
      _ ≤ (m : ℝ) * t := mul_le_mul hc1 ht hμ.le (le_trans (by positivity) hc1)
  -- a rational polynomial `ε/2`-close to `g` on the cube
  set g' : C(Law.cube d A, ℝ) := ⟨fun z => g z, hg.comp continuous_subtype_val⟩
  obtain ⟨_, ⟨P, rfl⟩, hdist⟩ := (dense_range_polyC (d := d) A).exists_dist_lt g' (half_pos hε)
  have hP : ∀ z ∈ Law.cube d A, |polyEval P z - g z| ≤ ε / 2 := fun z hz => by
    have := ContinuousMap.dist_apply_le_dist (f := polyC A P) (g := g') ⟨z, hz⟩
    rw [Real.dist_eq] at this
    exact this.trans (by rw [dist_comm]; exact hdist.le)
  -- the family index
  obtain ⟨j, hj1, hj2⟩ := exists_index_suppBase suppPolyBase ((A - 1, P, some (c, m)), m, none)
  have hAj : A - 1 + 1 = A := Nat.sub_add_cancel hA
  have hfj : (suppFamily suppPolyBase).f j = suppPolyTest A P (some (c, m)) m none := by
    rw [hj2]; simp only [suppPolyBase, hAj]
  refine ⟨j, by rw [hj1]; simp only [suppPolyBase, hAj], fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [hfj] at hz
    refine optCut_supp c m fun h => hz ?_
    simp [suppPolyTest, boxPolyTest, h]
  · rw [hfj]; exact supportedIn_suppPolyTest _ _ _ _ _
  rw [hfj]
  by_cases hzc : z ∈ Law.cube d A
  · set u := halfCut m (c.real.L z) * edgeCut A m z
    have hu0 : 0 ≤ u := mul_nonneg (halfCut_nonneg _ _) (edgeCut_nonneg _ _ _)
    have hu1 : u ≤ 1 := (mul_le_mul (halfCut_le_one _ _) (edgeCut_le_one _ _ _)
      (edgeCut_nonneg _ _ _) zero_le_one).trans (by norm_num)
    have hval : suppPolyTest A P (some (c, m)) m none z = polyEval P z * u := by
      simp only [suppPolyTest, boxPolyTest, optCut, phase, cubeClamp_of_mem hzc, u]; ring
    rw [hval]
    have hsplit : polyEval P z * u - g z = u * (polyEval P z - g z) - (1 - u) * g z := by ring
    rw [hsplit]
    have hrest : (1 - u) * |g z| ≤ ε / 2 := by
      by_cases hzC : z ∈ C
      · have hφ := hμC z hzC
        have hu : u = 1 := by
          simp only [u]
          rw [halfCut_of_one_le (hm1 _ (hφ.trans (min_le_left _ _))),
            edgeCut_of_one_le (hm1 _ (hφ.trans (min_le_right _ _))), mul_one]
        rw [hu, sub_self, zero_mul]; linarith
      · have hg2 : |g z| < ε / 2 := by
          by_contra hge
          exact hzC ⟨hzc, not_lt.1 hge⟩
        nlinarith [abs_nonneg (g z)]
    calc |u * (polyEval P z - g z) - (1 - u) * g z|
        ≤ |u * (polyEval P z - g z)| + |(1 - u) * g z| := abs_sub _ _
      _ = u * |polyEval P z - g z| + (1 - u) * |g z| := by
          rw [abs_mul u, abs_mul (1 - u), abs_of_nonneg hu0,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]
      _ ≤ 1 * (ε / 2) + ε / 2 := by
          have := mul_le_mul hu1 (hP z hzc) (abs_nonneg _) zero_le_one
          linarith
      _ = ε := by ring
  · -- off the cube both tests vanish
    have hnot : ¬ ∀ i, |z i| ≤ (A : ℝ) := fun h => hzc h
    have h1 : g z = 0 := by by_contra h; exact hnot (hsupp z h)
    have h2 : suppPolyTest A P (some (c, m)) m none z = 0 := by
      by_contra h; exact hnot (supportedIn_suppPolyTest _ _ _ _ _ z h)
    rw [h1, h2, sub_zero, abs_zero]; exact hε.le

/-- **Supported density passes to larger families**: if every test of `T` (with its box) is a
test of `T'`, then `T'` is supported-dense whenever `T` is (e.g. `T' = suppFamily (sumBase base)`,
whose `exists_index_of_suppFamily` gives the inclusion). -/
theorem IsSuppDense.of_tests_subset {Rs : SiteReflection d} {ρ : RealReflection Rs}
    {T T' : TestFamily d} (hT : IsSuppDense T ρ)
    (hsub : ∀ j, ∃ j', T'.A j' = T.A j ∧ T'.f j' = T.f j) : IsSuppDense T' ρ := by
  intro A hA g hg hs hsupp ε hε
  obtain ⟨j, hjA, hjs, hjsupp, hj⟩ := hT A hA g hg hs hsupp ε hε
  obtain ⟨j', hA', hf'⟩ := hsub j
  exact ⟨j', hA'.trans hjA, hf' ▸ hjs, by rw [hf']; exact hjsupp,
    fun z => by rw [hf']; exact hj z⟩

end StatMech.Ising.Scaling.LawL4
