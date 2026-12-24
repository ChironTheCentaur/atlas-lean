/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.SeparatingSet
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ZeroFieldCovariance

/-!
# Linear Prediction Across a Separating Set on `ℤ^d`

The finite graph bound of `SeparatingSet`, carried to the free state on `ℤ^d` at zero field for
every `β ≥ 0`. For a finite `S` write `G_S(a, b) = ∑_{x, y ∈ S} a_x b_y ⟨σ_x σ_y⟩` (`stateCov`).
Let `D ⊆ S` separate the supports of `f, h ≥ 0`.

* `freeState_exists_prediction`: some `b` supported in `D` has `G_S(b, b) = G_S(b, f + h)` and
  `2 G_S(f, h) ≤ G_S(b, b)`.
* `freeState_two_mul_stateCov_le`: if `G_S(b, f + h)² ≤ M G_S(b, b)` for all `b` supported in `D`,
  then `2 G_S(f, h) ≤ M`. This is inequality (29) of Shmalo's preprint (Zenodo 25190341).
* `freeState_two_mul_sum_le`: the same with a translation invariant kernel `G (y - x)` and explicit
  supports.
* `freeState_site_lower`: `exp (-4 d β) a_v² ≤ G_S(a, a)` for `v ∈ S`.

The minimizers in the boxes are bounded, by `freeState_site_lower` in finite volume, and `b` is a
limit point of them.

This is one input of the prediction bound of `PredictionGrowth`. That bound is still a hypothesis
there: this file does not prove it.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising.Criticality StatMech.Ising.SeparatingSet
open StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- `G_S(a, b) = ∑_{x, y ∈ S} a_x b_y ⟨σ_x σ_y⟩` in the free state at zero field. -/
noncomputable def stateCov (β : ℝ) (S : Finset (Site d)) (a b : Site d → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, a x * b y *
    ∫ ω, spin ω x * spin ω y ∂(freeState d β 0 : Measure (ConfigSpace (Site d)))

/-- `G_S(a, b)` in the box of size `n`. -/
noncomputable def boxCov (n : ℕ) (β : ℝ) (S : Finset (Site d)) (a b : Site d → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, a x * b y * boxExp d n β fun ω => spin ω x * spin ω y

/-- `G_S(a, b)` is the expectation of a product of two linear combinations of spins. -/
lemma stateCov_eq_integral (β : ℝ) (S : Finset (Site d)) (a b : Site d → ℝ) :
    stateCov β S a b = ∫ ω, (∑ x ∈ S, a x * spin ω x) * ∑ y ∈ S, b y * spin ω y
      ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) := by
  have hi : ∀ x y : Site d, Integrable (fun ω => a x * b y * (spin ω x * spin ω y))
      (freeState d β 0 : Measure (ConfigSpace (Site d))) := fun x y => by
    have := integrable_continuousMap (freeState d β 0 : Measure (ConfigSpace (Site d)))
      ((a x * b y) • (spinProdCM {x} * spinProdCM {y}))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [spinProdCM, spinProd]
  unfold stateCov
  simp_rw [← integral_const_mul]
  rw [integral_congr_ae (g := fun ω => ∑ x ∈ S, ∑ y ∈ S, a x * b y * (spin ω x * spin ω y))
    (ae_of_all _ fun ω => ?_), integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      hi x y]
  · exact sum_congr rfl fun x _ => (integral_finsetSum _ fun y _ => hi x y).symm
  · simp only [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma tendsto_boxPair {β : ℝ} (hβ : 0 ≤ β) (x y : Site d) :
    Tendsto (fun n => boxExp d n β fun ω => spin ω x * spin ω y) atTop
      (𝓝 (∫ ω, spin ω x * spin ω y ∂(freeState d β 0 : Measure (ConfigSpace (Site d))))) := by
  have := tendsto_boxExp hβ (mul_mem (Submodule.subset_span ⟨{x}, rfl⟩ : spinProdCM {x} ∈
    spinProdAlg d) (Submodule.subset_span ⟨{y}, rfl⟩ : spinProdCM {y} ∈ spinProdAlg d))
  refine (this.congr fun n => ?_).trans_eq ?_
  · congr 1; ext ω; simp [spinProdCM, spinProd]
  · congr 1; refine integral_congr_ae (ae_of_all _ fun ω => ?_); simp [spinProdCM, spinProd]

/-- Box forms converge, also when the vectors converge. -/
lemma tendsto_boxCov {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Site d)) {l : Filter ℕ} (hl : l ≤ atTop)
    {a b : ℕ → Site d → ℝ} {a₀ b₀ : Site d → ℝ} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun n => boxCov n β S (a n) (b n)) l (𝓝 (stateCov β S a₀ b₀)) :=
  tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    ((tendsto_pi_nhds.1 ha x).mul (tendsto_pi_nhds.1 hb y)).mul
      ((tendsto_boxPair hβ x y).mono_left hl)

/-- The restriction to the box of a vector, cut off outside `S`. -/
noncomputable def cutBox (n : ℕ) (S : Finset (Site d)) (a : Site d → ℝ) :
    {v : Site d // v ∈ boxFinset d n} → ℝ := fun x => if x.1 ∈ S then a x.1 else 0

lemma sum_cutBox {n : ℕ} {S : Finset (Site d)} (hS : S ⊆ boxFinset d n) (a : Site d → ℝ)
    (F : Site d → ℝ) : ∑ x, cutBox n S a x * F x.1 = ∑ x ∈ S, a x * F x := by
  have : ∀ x : {v : Site d // v ∈ boxFinset d n}, cutBox n S a x * F x.1 =
      (fun y => if y ∈ S then a y * F y else 0) x.1 := fun x => by
    by_cases h : x.1 ∈ S <;> simp [cutBox, h]
  simp_rw [this]
  rw [Finset.sum_coe_sort (boxFinset d n) (fun y => if y ∈ S then a y * F y else 0),
    Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- The box form is the covariance form of the finite graph. -/
lemma spinCov_cutBox {n : ℕ} {S : Finset (Site d)} (hS : S ⊆ boxFinset d n) (β : ℝ)
    (a b : Site d → ℝ) :
    spinCov (graphS d (boxFinset d n)).edgeFinset (fun _ => β) (cutBox n S a) (cutBox n S b) =
      boxCov n β S a b := by
  have h : ∀ x y : {v : Site d // v ∈ boxFinset d n},
      spinCov (graphS d (boxFinset d n)).edgeFinset (fun _ => β) (Pi.single x 1) (Pi.single y 1) =
        boxExp d n β fun ω => spin ω x.1 * spin ω y.1 := fun x y => by
    unfold spinCov boxExp
    simp only [lin_single, spin_extendBox _ x.2, spin_extendBox _ y.2]
  rw [spinCov_eq_sum_sum]
  simp_rw [h, mul_assoc, ← mul_sum]
  unfold boxCov
  simp_rw [mul_assoc, ← mul_sum]
  rw [← sum_cutBox hS a fun x => ∑ y ∈ S, b y * boxExp d n β fun ω => spin ω x * spin ω y]
  exact sum_congr rfl fun x _ => by
    rw [← sum_cutBox hS b fun y => boxExp d n β fun ω => spin ω x.1 * spin ω y]

/-- The couplings at one site of a box add up to at most `2 d β`. -/
lemma sum_couplings_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (v : {v : Site d // v ∈ boxFinset d n}) :
    ∑ e ∈ (graphS d (boxFinset d n)).edgeFinset with v ∈ e, |β| ≤ 2 * d * β := by
  rw [sum_const, nsmul_eq_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  have h : ((graphS d (boxFinset d n)).edgeFinset.filter fun e => v ∈ e).card ≤
      ((hypercubicLattice d).incidenceFinset v.1).card := by
    refine card_le_card_of_injOn (fun e => Sym2.map Subtype.val e) ?_
      fun a _ b _ hab => Sym2.map.injective Subtype.val_injective hab
    intro e he
    rw [mem_coe, mem_filter, SimpleGraph.mem_edgeFinset] at he
    rw [mem_coe, SimpleGraph.mem_incidenceFinset]
    exact ⟨by
      obtain ⟨h1, -⟩ := he
      induction e using Sym2.inductionOn with
      | _ x y => exact h1, Sym2.mem_map.2 ⟨v, he.2, rfl⟩⟩
  rw [SimpleGraph.card_incidenceFinset_eq_degree] at h
  exact_mod_cast h.trans (degree_le d v.1)

lemma boxCov_site_lower {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {S : Finset (Site d)}
    (hS : S ⊆ boxFinset d n) (a : Site d → ℝ) {v : Site d} (hv : v ∈ S) :
    Real.exp (-(4 * d * β)) * a v ^ 2 ≤ boxCov n β S a a := by
  have := site_lower_bound _ (fun _ => β) (sum_couplings_le hβ n ⟨v, hS hv⟩) (cutBox n S a)
  rw [spinCov_cutBox hS] at this
  simp only [cutBox, hv, ite_true] at this
  convert this using 4
  ring

/-- **Lower bound at one site** in the free state: `exp (-4 d β) a_v² ≤ G_S(a, a)`. -/
theorem freeState_site_lower {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Site d)) (a : Site d → ℝ)
    {v : Site d} (hv : v ∈ S) : Real.exp (-(4 * d * β)) * a v ^ 2 ≤ stateCov β S a a := by
  refine ge_of_tendsto (tendsto_boxCov hβ S le_rfl tendsto_const_nhds tendsto_const_nhds) ?_
  filter_upwards [eventually_subset_boxFinset S] with n hn
  exact boxCov_site_lower hβ hn a hv

/-- The finite graph bound in a box. -/
lemma boxCov_exists_prediction {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {S D : Finset (Site d)} (hDS : D ⊆ S)
    (hS : S ⊆ boxFinset d n) (I : Set (Site d))
    (hsep : ∀ x y, (hypercubicLattice d).Adj x y → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I))
    {f h : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) :
    ∃ b : Site d → ℝ, (∀ x ∉ D, b x = 0) ∧ boxCov n β S b b = boxCov n β S b (f + h) ∧
      2 * boxCov n β S f h ≤ boxCov n β S b b ∧
      boxCov n β S b b ≤ boxCov n β S (f + h) (f + h) := by
  let D' : Finset {v : Site d // v ∈ boxFinset d n} := univ.filter fun x => x.1 ∈ D
  have hD' : ∀ x, x ∈ D' ↔ x.1 ∈ D := fun x => by simp [D']
  obtain ⟨b, hb, hbb, hle⟩ := exists_prediction (D := D')
    (E := (graphS d (boxFinset d n)).edgeFinset) (J := fun _ => β)
    (fun e he => (graphS d (boxFinset d n)).not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.1 he))
    (fun _ _ => hβ) (Subtype.val ⁻¹' I)
    (fun x y hxy hx hy => hsep x.1 y.1 (SimpleGraph.mem_edgeFinset.1 hxy)
      (mt (hD' x).2 hx) (mt (hD' y).2 hy))
    (f := cutBox n S f) (h := cutBox n S h)
    (fun x => by unfold cutBox; split_ifs; exacts [hf0 _, le_rfl])
    (fun x => by unfold cutBox; split_ifs; exacts [hh0 _, le_rfl])
    (fun x hx => by simp [cutBox, hf x.1 hx]) (fun x hx => by simp [cutBox, hh x.1 hx])
  let b' : Site d → ℝ := fun x => if hx : x ∈ boxFinset d n then b ⟨x, hx⟩ else 0
  have hb' : ∀ x ∉ D, b' x = 0 := fun x hx => by
    by_cases h : x ∈ boxFinset d n
    · simp only [b', h, dite_true]; exact hb _ (mt (hD' _).1 hx)
    · exact dite_eq_right h
  have e1 : b = cutBox n S b' := by
    ext x
    by_cases hx : x.1 ∈ S
    · simp only [cutBox, hx, ite_true]
      have : b' x.1 = b x := dite_eq_left x.2
      exact this.symm
    · simp only [cutBox, hx, ite_false]
      exact hb _ fun h => hx (hDS ((hD' x).1 h))
  have e2 : cutBox n S f + cutBox n S h = cutBox n S (f + h) := by
    ext x; by_cases hx : x.1 ∈ S <;> simp [cutBox, hx]
  have hpos := spinCov_self_nonneg (graphS d (boxFinset d n)).edgeFinset (fun _ => β)
    (cutBox n S (f + h) - b)
  rw [e2] at hbb
  rw [spinCov_sub_left, spinCov_sub_right, spinCov_sub_right, spinCov_comm _ _ _ b, ← hbb] at hpos
  rw [e1] at hbb hle hpos
  simp only [spinCov_cutBox hS] at hbb hle hpos
  exact ⟨b', hb', hbb, hle, by linarith⟩

/-- **Linear prediction across a separating set on `ℤ^d`**, in the free state at zero field and any
`β ≥ 0`. Let `D ⊆ S` be finite, let every lattice edge that avoids `D` lie inside `I` or outside
`I`, and let `f, h ≥ 0` be supported inside and outside `I`. Then some `b` supported in `D` has
`G_S(b, b) = G_S(b, f + h)` and `2 G_S(f, h) ≤ G_S(b, b)`. -/
theorem freeState_exists_prediction {β : ℝ} (hβ : 0 ≤ β) {S D : Finset (Site d)} (hDS : D ⊆ S)
    (I : Set (Site d))
    (hsep : ∀ x y, (hypercubicLattice d).Adj x y → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I))
    {f h : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) :
    ∃ b : Site d → ℝ, (∀ x ∉ D, b x = 0) ∧ stateCov β S b b = stateCov β S b (f + h) ∧
      2 * stateCov β S f h ≤ stateCov β S b b := by
  obtain ⟨b, hb⟩ := Filter.Eventually.choice ((eventually_subset_boxFinset S).mono fun n hn =>
    boxCov_exists_prediction hβ hDS hn I hsep hf0 hh0 hf hh)
  set F := f + h
  have hFF := tendsto_boxCov hβ S le_rfl (tendsto_const_nhds (x := F)) (tendsto_const_nhds (x := F))
  set Q := stateCov β S F F + 1
  set κ := Real.exp (-(4 * d * β))
  have hκ : 0 < κ := Real.exp_pos _
  have hbd : ∀ᶠ n in atTop, b n ∈ Set.pi Set.univ fun _ : Site d =>
      Set.Icc (-(Q / κ + 1)) (Q / κ + 1) := by
    filter_upwards [hb, eventually_subset_boxFinset S, hFF.eventually_lt_const (lt_add_one _)]
      with n hn hS hQ x _
    have h2 : b n x ^ 2 ≤ Q / κ := by
      by_cases hx : x ∈ D
      · rw [le_div_iff₀ hκ, mul_comm]
        exact (boxCov_site_lower hβ hS (b n) (hDS hx)).trans (hn.2.2.2.trans hQ.le)
      · have h3 : 0 ≤ Q := by
          have := hn.2.2.2.trans hQ.le
          refine le_trans ?_ this
          rw [← spinCov_cutBox hS]
          exact SeparatingSet.spinCov_self_nonneg _ _ _
        rw [hn.1 x hx]; simpa using div_nonneg h3 hκ.le
    exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (b n x)])
      (by linarith [sq_nonneg (b n x)]))
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b₀, -, hb₀⟩ := (isCompact_univ_pi fun _ : Site d => isCompact_Icc).ultrafilter_le_nhds
    (U.map b) (le_principal_iff.2 (hU hbd))
  have hlim : Tendsto b (U : Filter ℕ) (𝓝 b₀) := hb₀
  have hbU := hb.filter_mono hU
  have t1 := tendsto_boxCov hβ S hU hlim hlim
  have t2 := tendsto_boxCov hβ S hU hlim (tendsto_const_nhds (x := F))
  have t3 := tendsto_boxCov hβ S hU (tendsto_const_nhds (x := f)) (tendsto_const_nhds (x := h))
  refine ⟨b₀, fun x hx => ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_pi_nhds.1 hlim x)
      (tendsto_const_nhds.congr' (hbU.mono fun n hn => (hn.1 x hx).symm))
  · exact tendsto_nhds_unique t1 (t2.congr' (hbU.mono fun n hn => hn.2.1.symm))
  · exact le_of_tendsto_of_tendsto (t3.const_mul 2) t1 (hbU.mono fun n hn => hn.2.2.1)

/-- **A bound for every prediction from `D` bounds the correlation across `D`**: if
`G_S(b, f + h)² ≤ M G_S(b, b)` for all `b` supported in `D`, then `2 G_S(f, h) ≤ M`. -/
theorem freeState_two_mul_stateCov_le {β : ℝ} (hβ : 0 ≤ β) {S D : Finset (Site d)} (hDS : D ⊆ S)
    (I : Set (Site d))
    (hsep : ∀ x y, (hypercubicLattice d).Adj x y → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I))
    {f h : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ I, f x = 0) (hh : ∀ x ∈ I, h x = 0) {M : ℝ} (hM : 0 ≤ M)
    (H : ∀ b : Site d → ℝ, (∀ x ∉ D, b x = 0) →
      stateCov β S b (f + h) ^ 2 ≤ M * stateCov β S b b) : 2 * stateCov β S f h ≤ M := by
  obtain ⟨b, hb, hbb, hle⟩ := freeState_exists_prediction hβ hDS I hsep hf0 hh0 hf hh
  refine hle.trans ?_
  have h1 := H b hb
  rw [← hbb, pow_two] at h1
  rcases le_or_gt (stateCov β S b b) 0 with h0 | h0
  · exact h0.trans hM
  · exact le_of_mul_le_mul_right h1 h0

/-- Vectors supported in `A` and `B` only see `A × B`. -/
lemma stateCov_eq_sum {β : ℝ} {G : Site d → ℝ}
    (hG : ∀ x y, ∫ ω, spin ω x * spin ω y ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) =
      G (y - x)) {S A B : Finset (Site d)} (hA : A ⊆ S) (hB : B ⊆ S) {a b : Site d → ℝ}
    (ha : ∀ x ∉ A, a x = 0) (hb : ∀ x ∉ B, b x = 0) :
    stateCov β S a b = ∑ x ∈ A, ∑ y ∈ B, a x * G (y - x) * b y := by
  unfold stateCov
  rw [← sum_subset hA fun x _ hx => sum_eq_zero fun y _ => by rw [ha x hx, zero_mul, zero_mul]]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_subset hB fun y _ hy => by rw [hb y hy, mul_zero, zero_mul]]
  exact sum_congr rfl fun y _ => by rw [hG]; ring

/-- `freeState_two_mul_stateCov_le` for a kernel `⟨σ_x σ_y⟩ = G (y - x)`: `f, h ≥ 0` are supported
in the finite sets `F` and `H`, which `D` separates. -/
theorem freeState_two_mul_sum_le {β : ℝ} (hβ : 0 ≤ β) {G : Site d → ℝ}
    (hG : ∀ x y, ∫ ω, spin ω x * spin ω y ∂(freeState d β 0 : Measure (ConfigSpace (Site d))) =
      G (y - x)) {F H D : Finset (Site d)} (I : Set (Site d))
    (hsep : ∀ x y, (hypercubicLattice d).Adj x y → x ∉ D → y ∉ D → (x ∈ I ↔ y ∈ I))
    (hFI : ∀ x ∈ F, x ∈ I) (hHI : ∀ x ∈ H, x ∉ I)
    {f h : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∀ x ∉ F, f x = 0) (hh : ∀ x ∉ H, h x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hpred : ∀ b : Site d → ℝ, (∑ x ∈ D, ∑ y ∈ F ∪ H, b x * G (y - x) * (f y + h y)) ^ 2 ≤
      B * ∑ x ∈ D, ∑ y ∈ D, b x * G (y - x) * b y) :
    2 * ∑ x ∈ F, ∑ y ∈ H, f x * G (y - x) * h y ≤ B := by
  have hDS : D ⊆ D ∪ (F ∪ H) := subset_union_left
  have hFH : F ∪ H ⊆ D ∪ (F ∪ H) := subset_union_right
  rw [← stateCov_eq_sum hG (subset_union_left.trans hFH) (subset_union_right.trans hFH) hf hh]
  refine freeState_two_mul_stateCov_le hβ hDS I hsep hf0 hh0 (fun x hx => hf x (mt (hFI x) hx))
    (fun x hx => hh x fun h => hHI x h hx) hB fun b hb => ?_
  rw [stateCov_eq_sum hG hDS hDS hb hb, stateCov_eq_sum hG hDS hFH hb fun x hx => ?_]
  · exact hpred b
  · rw [mem_union, not_or] at hx
    rw [Pi.add_apply, hf x hx.1, hh x hx.2, add_zero]

end StatMech.Ising.Scaling.Field
