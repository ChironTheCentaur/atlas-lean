/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensity
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RawDiffInversion
public import Mathlib.Topology.PartitionOfUnity

/-!
# The separated density at order zero from the lattice bounds

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587):
the limit moments on separated supports have a density (`sec:regularity`), here obtained from the
lattice route of `sec:raw` (`eq:rawdiff` at `m = 0, 1`) instead of the continuum argument.

* `S d hd k x = lim_m F_{n_m}(⌊n_m x⌋)` along `isingSubseq`, defined everywhere;
* `isingMoment_sum` (multilinearity of the limit moments in the one-label tests) and
  `isingMoment_eq_zero_of_eq_zero` (a vanishing label kills the moment);
* `local_rep`: under `RawDiffBound d k`, about every `x₀ ∈ 𝒞_k`, `S` agrees on a closed ball with
  the density of `lattice_limit_identify` (#1172), so it is continuous there and represents the
  moments of product tests supported in smaller balls;
* `sepRep`: a partition of unity on `ℝ^d` and a Lebesgue number of the cover of the compact set
  `∏_i tsupport t_i ⊆ 𝒞_k` extend the representation to every separated product test;
* `separatedDensity_zero_of_rawDiffBound : RawDiffBound d k → SeparatedDensity hd 0 k`, and for
  `d = 3`, `separatedDensity_zero_of_hcutDecay : HcutDecay k → SeparatedDensity _ 0 k` (#1181).

No rotation or translation invariance is used.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.SepDensity

open MeasureTheory Filter Topology Finset Metric
open StatMech.Ising.Scaling.Transfer StatMech.Lattice StatMech.Ising.Scaling

variable {d : ℕ}

/-! ## Multilinearity of the limit moments -/

theorem latticeField_finsetSum {ι : Type*} (A n : ℕ) (s : Finset ι)
    (g : ι → (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (fun y => ∑ a ∈ s, g a y) ω = ∑ a ∈ s, latticeField d A n (g a) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := latticeField_smul (d := d) A n 0 (fun _ => (0 : ℝ)) ω
    rw [zero_mul] at h
    rw [Finset.sum_empty]
    convert h using 2
    funext y
    simp
  | insert a s ha ih =>
    have : (fun y => ∑ b ∈ insert a s, g b y) = g a + fun y => ∑ b ∈ s, g b y := by
      funext y; simp [Finset.sum_insert ha]
    rw [this, latticeField_add, ih, Finset.sum_insert ha]


/-- **Multilinearity of the lattice moments**: if `t_i = Σ_a g_{i,a}`, then
`⟨∏_i Φ(t_i)⟩ = Σ_α ⟨∏_i Φ(g_{i,α_i})⟩`. -/
theorem fieldMoment_sum {k : ℕ} {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Fin k → ℕ) (g : Fin k → ι → (Fin d → ℝ) → ℝ) :
    fieldMoment d n k A (fun i y => ∑ a, g i a y) =
      ∑ α : Fin k → ι, fieldMoment d n k A (fun i => g i (α i)) := by
  unfold fieldMoment
  simp_rw [latticeField_finsetSum]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact integral_finsetSum _ fun α _ => integrable_prod_latticeField A n _

/-- **Multilinearity of the limit moments** (continuous pieces, radii `A_i ≥ 1`). -/
theorem isingMoment_sum [MomentScales d] (hd : 2 < d) {k : ℕ} {ι : Type*} [Fintype ι]
    {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) {g : Fin k → ι → (Fin d → ℝ) → ℝ}
    (hg : ∀ i a, Continuous (g i a)) :
    isingMoment hd k A (fun i y => ∑ a, g i a y) =
      ∑ α : Fin k → ι, isingMoment hd k A (fun i => g i (α i)) := by
  have hc : ∀ i, Continuous fun y => ∑ a, g i a y := fun i =>
    continuous_finsetSum _ fun a _ => hg i a
  have h1 := tendsto_isingMoment hd hc hA
  have h2 : Tendsto (fun n => ∑ α : Fin k → ι,
      fieldMoment d (isingSubseq hd n) k A (fun i => g i (α i))) atTop
      (𝓝 (∑ α : Fin k → ι, isingMoment hd k A (fun i => g i (α i)))) :=
    tendsto_finsetSum _ fun α _ => tendsto_isingMoment hd (fun i => hg i (α i)) hA
  simp_rw [fieldMoment_sum] at h1
  exact tendsto_nhds_unique h1 h2

/-- A label with the zero test kills the limit moment. -/
theorem isingMoment_eq_zero_of_eq_zero [MomentScales d] (hd : 2 < d) {k : ℕ} {A : Fin k → ℕ}
    (hA : ∀ i, 1 ≤ A i) {t : Fin k → (Fin d → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    {i₀ : Fin k} (h0 : ∀ y, t i₀ y = 0) : isingMoment hd k A t = 0 := by
  have h1 := tendsto_isingMoment hd ht hA
  have hz : ∀ n, fieldMoment d n k A t = 0 := by
    intro n
    unfold fieldMoment
    have : ∀ ω, latticeField d (A i₀) n (t i₀) ω = 0 := by
      intro ω
      have := latticeField_finsetSum (d := d) (A i₀) n (∅ : Finset (Fin 1)) (fun _ => t i₀) ω
      simp only [Finset.sum_empty] at this
      rw [← this]
      congr 1
      funext y
      exact h0 y
    have hp : ∀ ω, ∏ i, latticeField d (A i) n (t i) ω = 0 := fun ω =>
      Finset.prod_eq_zero (Finset.mem_univ i₀) (this ω)
    simp only [hp, integral_zero]
  simp_rw [hz] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ## The global density -/

/-- **The density**: `S(x) = lim_m F_{n_m}(⌊n_m x⌋)` along `isingSubseq` (`limUnder`, defined
for every `x`; it is the limit on `𝒞_k` under `RawDiffBound`). -/
noncomputable def S [MomentScales d] (hd : 2 < d) (k : ℕ) (x : Fin k → Fin d → ℝ) : ℝ :=
  limUnder atTop fun m => roundedCorr d (isingSubseq hd m) k x

/-- **Local representation**: about every `x₀ ∈ 𝒞_k` there is `r > 0` with `S` continuous on the
closed ball and `M_k^A(t) = ∫ S ∏ t` for product tests in sup balls of radius `s < r`. -/
theorem local_rep [MomentScales d]
    (hd : 2 < d) {k : ℕ} (h : RawDiffBound d k) {x₀ : Fin k → Fin d → ℝ}
    (hx₀ : x₀ ∈ sepSet d k) :
    ∃ r > 0, ContinuousOn (S hd k) (closedBall x₀ r) ∧
      ∀ s, 0 ≤ s → s < r → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
        ∀ t : Fin k → (Fin d → ℝ) → ℝ, ProdTestIn x₀ s t →
          (∀ i, SupportedIn (A i : ℝ) (t i)) →
          isingMoment hd k A t = ∫ x, S hd k x * ∏ i, t i (x i) := by
  obtain ⟨r, hr, C, hC, N₀, hB, hL⟩ := h x₀ hx₀
  obtain ⟨f, hfc, hconv, hrep⟩ := lattice_limit_identify hd x₀ hr hC N₀ hB hL
  have hSf : Set.EqOn (S hd k) f (closedBall x₀ r) := fun x hx =>
    (hconv.tendsto_at hx).limUnder_eq
  refine ⟨r, hr, hfc.congr hSf, fun s hs hsr A hA t ht htA => ?_⟩
  rw [hrep s hs hsr A hA t ht htA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : ∏ i, t i (x i) = 0
  · simp [hx]
  · have hall : ∀ i, x i ∈ closedBall (x₀ i) s := fun i =>
      ht.2 i _ ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _))
    have hxb : x ∈ closedBall x₀ r := by
      rw [mem_closedBall]
      exact ((dist_pi_le_iff hs).mpr fun i => mem_closedBall.mp (hall i)).trans hsr.le
    simp only [hSf hxb]

theorem continuousOn_S [MomentScales d] (hd : 2 < d) {k : ℕ} (h : RawDiffBound d k) :
    ContinuousOn (S hd k) (sepSet d k) := by
  intro x hx
  obtain ⟨r, hr, hc, -⟩ := local_rep hd h hx
  exact (hc.continuousAt (closedBall_mem_nhds x hr)).continuousWithinAt

/-! ## Separated product tests -/

theorem tsupport_subset_cube {A : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : SupportedIn A f) :
    tsupport f ⊆ {y | ∀ i, |y i| ≤ A} := by
  refine closure_minimal (fun y hy => hf y hy) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp (continuous_apply i))
    continuous_const

theorem isCompact_tsupport_of_supportedIn {A : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : SupportedIn A f) : IsCompact (tsupport f) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -A) (b := A)).of_isClosed_subset
    (isClosed_tsupport f) fun y hy => ?_
  intro i _
  exact abs_le.mp (tsupport_subset_cube hf hy i)

/-- Separation passes to the closed supports. -/
theorem le_dist_of_mem_tsupport {k : ℕ} {δ : ℝ} {t : Fin k → (Fin d → ℝ) → ℝ}
    (ht : SepProdTest δ t) {i i' : Fin k} (hii : i ≠ i') {y y' : Fin d → ℝ}
    (hy : y ∈ tsupport (t i)) (hy' : y' ∈ tsupport (t i')) : δ ≤ dist y y' := by
  have hsub : Function.support (t i) ×ˢ Function.support (t i') ⊆
      {p : (Fin d → ℝ) × (Fin d → ℝ) | δ ≤ dist p.1 p.2} :=
    fun p hp => ht.2 i i' hii p.1 p.2 hp.1 hp.2
  have hcl : IsClosed {p : (Fin d → ℝ) × (Fin d → ℝ) | δ ≤ dist p.1 p.2} :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have := closure_minimal hsub hcl
  rw [closure_prod_eq] at this
  exact this (Set.mk_mem_prod hy hy')

/-- **Representation on separated product tests.** -/
theorem sepRep [MomentScales d] (hd : 2 < d) {k : ℕ} (h : RawDiffBound d k) {δ : ℝ} (hδ : 0 < δ)
    {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ t)
    (htA : ∀ i, SupportedIn (A i : ℝ) (t i)) :
    isingMoment hd k A t = ∫ x, S hd k x * ∏ i, t i (x i) := by
  classical
  -- the compact set of configurations where the test lives
  set Kt : Set (Fin k → Fin d → ℝ) := Set.pi Set.univ fun i => tsupport (t i) with hKt
  have hKc : IsCompact Kt := isCompact_univ_pi fun i => isCompact_tsupport_of_supportedIn (htA i)
  have hKsep : Kt ⊆ sepSet d k := by
    intro x hx i i' hii heq
    have := le_dist_of_mem_tsupport ht hii (hx i (Set.mem_univ _)) (hx i' (Set.mem_univ _))
    rw [heq, dist_self] at this
    linarith
  -- local radii and a Lebesgue number
  choose! rr hrr hrc hrrep using fun x (hx : x ∈ sepSet d k) => local_rep hd h hx
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hKc
    (c := fun x : Kt => ball (x : Fin k → Fin d → ℝ) (rr x / 2)) (fun _ => isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrr x (hKsep hx)))⟩)
  -- a finite cover of the one-label supports by small balls
  set T : Set (Fin d → ℝ) := ⋃ i, tsupport (t i) with hT
  have hTc : IsCompact T := isCompact_iUnion fun i => isCompact_tsupport_of_supportedIn (htA i)
  obtain ⟨cs, -, hcs⟩ := hTc.elim_nhds_subcover (fun c => ball c (ε / 4))
    (fun c _ => ball_mem_nhds c (by linarith))
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hTc.isClosed
    (fun c : cs => ball (c : Fin d → ℝ) (ε / 4)) (fun _ => isOpen_ball)
    (fun y hy => by
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp (hcs hy)
      exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hyc⟩)
  -- the pieces
  set g : Fin k → cs → (Fin d → ℝ) → ℝ := fun i c y => t i y * ρ c y with hg
  have hgc : ∀ i c, Continuous (g i c) := fun i c => (ht.1 i).mul (ρ c).continuous
  have hsum : t = fun i y => ∑ c, g i c y := by
    funext i y
    simp only [hg, ← Finset.mul_sum]
    by_cases hy : y ∈ T
    · have h1 := ρ.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h1
      rw [h1, mul_one]
    · have : y ∉ tsupport (t i) := fun h' => hy (Set.mem_iUnion.mpr ⟨i, h'⟩)
      rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  -- each piece is represented
  have hpiece : ∀ α : Fin k → cs,
      isingMoment hd k A (fun i => g i (α i)) =
        ∫ x, S hd k x * ∏ i, g i (α i) (x i) ∧
      Integrable fun x => S hd k x * ∏ i, g i (α i) (x i) := by
    intro α
    by_cases hz : ∃ i, ∀ y, g i (α i) y = 0
    · obtain ⟨i₀, hi₀⟩ := hz
      have hprod : ∀ x : Fin k → Fin d → ℝ, ∏ i, g i (α i) (x i) = 0 := fun x =>
        Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀ _)
      simp only [hprod, mul_zero, integral_zero]
      exact ⟨isingMoment_eq_zero_of_eq_zero hd hA (fun i => hgc i (α i)) hi₀, integrable_zero _ _ _⟩
    · push Not at hz
      choose z hz using hz
      have hzK : z ∈ Kt := fun i _ => subset_tsupport _ (left_ne_zero_of_mul (hz i))
      obtain ⟨⟨x₀, hx₀K⟩, hball⟩ := hleb z hzK
      have hx₀ : x₀ ∈ sepSet d k := hKsep hx₀K
      have hr := hrr x₀ hx₀
      have hnear : ∀ i y, g i (α i) y ≠ 0 → dist y (z i) < ε := by
        intro i y hy
        have h1 : y ∈ ball ((α i : cs) : Fin d → ℝ) (ε / 4) :=
          hρ (α i) (subset_tsupport _ (right_ne_zero_of_mul hy))
        have h2 : z i ∈ ball ((α i : cs) : Fin d → ℝ) (ε / 4) :=
          hρ (α i) (subset_tsupport _ (right_ne_zero_of_mul (hz i)))
        rw [mem_ball] at h1 h2
        have := dist_triangle_right y (z i) ((α i : cs) : Fin d → ℝ)
        linarith
      have hP : ProdTestIn x₀ (rr x₀ / 2) fun i => g i (α i) := by
        refine ⟨fun i => hgc i (α i), fun i y hy => ?_⟩
        set z' := Function.update z i y
        have hz' : z' ∈ ball z ε := by
          rw [mem_ball, dist_pi_lt_iff hε]
          intro j
          by_cases hj : j = i
          · subst hj; simp only [z', Function.update_self]; exact hnear j y hy
          · simp only [z', Function.update_of_ne hj, dist_self]; exact hε
        have := hball hz'
        rw [mem_ball] at this
        have hi : dist (z' i) (x₀ i) ≤ dist z' x₀ := dist_le_pi_dist z' x₀ i
        simp only [z', Function.update_self] at hi
        rw [mem_closedBall]
        linarith
      have hsA : ∀ i, SupportedIn (A i : ℝ) (g i (α i)) := fun i y hy =>
        htA i y (left_ne_zero_of_mul hy)
      refine ⟨hrrep x₀ hx₀ (rr x₀ / 2) (by linarith) (by linarith) A hA _ hP hsA, ?_⟩
      exact (continuous_mul_prod_of_continuousOn (by linarith) (half_lt_self hr)
        ((hrc x₀ hx₀).mono ball_subset_closedBall) hP).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_prod (by linarith) _ hP.2)
  -- sum up
  rw [hsum, isingMoment_sum hd hA hgc]
  have : (fun x => S hd k x * ∏ i, ∑ c, g i c (x i)) =
      fun x => ∑ α : Fin k → cs, S hd k x * ∏ i, g i (α i) (x i) := by
    funext x
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [this, integral_finsetSum _ fun α _ => (hpiece α).2]
  exact Finset.sum_congr rfl fun α _ => (hpiece α).1

/-! ## The order-zero separated density -/

/-- **`SeparatedDensity` at order zero from `eq:rawdiff` at `m = 0, 1`.** -/
theorem separatedDensity_zero_of_rawDiffBound [MomentScales d]
    (hd : 2 < d) {k : ℕ} (h : RawDiffBound d k) :
    SeparatedDensity hd 0 k := by
  refine ⟨S hd k, continuousOn_S hd h, fun δ hδ A hA t ht htA => sepRep hd h hδ hA ht htA,
    fun K hK hKc => ?_⟩
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((continuousOn_S hd h).mono hK)
  refine ⟨1, one_pos, C, fun m hm x hx v _ => ?_⟩
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  simpa [fdiff_zero, Real.norm_eq_abs] using hC x hx

/-- **`SeparatedDensity` at order zero in `d = 3` from the frequency-side decay** (#1181). -/
theorem separatedDensity_zero_of_hcutDecay [MomentScales 3]
    {k : ℕ} (h : RawDiffInversion.HcutDecay k) :
    SeparatedDensity (by norm_num : 2 < 3) 0 k :=
  separatedDensity_zero_of_rawDiffBound _ (RawDiffInversion.rawDiffBound_of_hcutDecay h)

end StatMech.Ising.Scaling.SepDensity
