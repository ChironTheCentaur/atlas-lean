/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGFirstOrder
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.UrsellSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.RandomCurrentTraceLaw

/-!
# Gaussian (Newman-type) upper bound for Ising correlations at every order

For a ferromagnetic Ising model at zero field (C. M. Newman, *Inequalities for Ising models and
field theories which obey the Lee–Yang theorem*, Comm. Math. Phys. 41 (1975); in the random-current
form of M. Aizenman, Comm. Math. Phys. 86 (1982), Prop. 5.2):

  `⟨σ_A⟩ ≤ ∑_{b ∈ A, b ≠ a} ⟨σ_a σ_b⟩ ⟨σ_{A ∖ {a, b}}⟩`   for every `a ∈ A`,

and hence, by induction on `|A|`, `⟨σ_A⟩ ≤ (|A| - 1)!! M^{|A|/2}` whenever every two-point
function of distinct sites of `A` is `≤ M`.

## Route

* `exists_conn_of_sources`: if `∂n₁ = A ∋ a` then `a` is joined in `n₁ + n₂` to some other
  `b ∈ A` (the cluster of `a` carries an even number of sources, `agt_even_card_sources_inter`).
* `newman_currentSum_le`: summing `1 ≤ ∑_b 1_{a ↔ b}` against `w(n₁) w(n₂)` and the single-graph
  switching lemma `sourcePairConnSum_pairSrc_eq_mul_currentSum` give
  `Z(A) Z(∅) ≤ ∑_b Z(A ∆ {a,b}) Z({a,b})`; `newman_expectationJ_le` divides by `Z(∅)²`.
* `newman_critFree_le`: the same on the critical free state, through the free boxes
  (`expectationJ_graphS_eq_integral_freeMeasure`, `freeMeasure_spinProd_tendsto`).
* `critFree_spinProd_le_wick`: the induction on `|A|`.
* `gaussianMomentBound`: the indexed form used by `SepUniformBound` (repeated sites collapse to
  the set of sites of odd multiplicity; odd orders vanish by spin flip).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped symmDiff

namespace StatMech.Ising.Scaling.Transfer

open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Ising.Scaling.LatticeReflection

/-! ## A. Finite graphs: Newman's recursion from the switching lemma -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `∂n₁ = A` and `a ∈ A`, then `a` is connected in `n₁ + n₂` to another point of `A`. -/
lemma exists_conn_of_sources (p q : ↥G.edgeFinset → ℕ) {A : Finset V} {a : V} (ha : a ∈ A)
    (hp : Sharpness.sources G (ofEdgeFun G p) = A) :
    ∃ b ∈ A.erase a, CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) a b := by
  classical
  set m : Current V := ofEdgeFun G (fun e => p e + q e) with hm
  set C : Finset V := Finset.univ.filter (fun y => CurrentConnected G m a y) with hCdef
  have hle : ∀ e, ofEdgeFun G p e ≤ m e := by
    intro e
    simp only [hm, ofEdgeFun]
    split_ifs <;> omega
  have hC : ∀ x y, G.Adj x y → 1 ≤ m s(x, y) → (x ∈ C ↔ y ∈ C) := by
    intro x y hadj h1
    have hxy : (currentSubgraph G m).Adj x y := ⟨hadj, h1⟩
    simp only [hCdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => SimpleGraph.Reachable.trans h hxy.reachable,
      fun h => SimpleGraph.Reachable.trans h hxy.reachable.symm⟩
  have heven := agt_even_card_sources_inter G (ofEdgeFun G p) m hle C hC
  rw [hp] at heven
  by_contra hno
  push Not at hno
  have hsingle : A ∩ C = {a} := by
    ext y
    simp only [Finset.mem_inter, hCdef, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hyA, hyC⟩
      by_contra hya
      exact hno y (Finset.mem_erase.mpr ⟨hya, hyA⟩) hyC
    · rintro rfl
      exact ⟨ha, CurrentConnected.refl G m _⟩
  rw [hsingle, Finset.card_singleton] at heven
  exact Nat.not_even_one heven

open Classical in
/-- **Newman's recursion, cleared form**: `Z(A) Z(∅) ≤ ∑_{b ∈ A ∖ {a}} Z(A ∆ {a,b}) Z({a,b})`. -/
theorem newman_currentSum_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) {a : V} (ha : a ∈ A) :
    currentSum G β J A * currentSum G β J ∅ ≤
      ∑ b ∈ A.erase a, currentSum G β J (A ∆ pairSrc a b) * currentSum G β J (pairSrc a b) := by
  rw [← sourcePairSum_eq_mul, Finset.sum_congr rfl
    (fun b _ => (sourcePairConnSum_pairSrc_eq_mul_currentSum G β J A a b).symm)]
  set F : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
          then weight G β J (ofEdgeFun G pq.2) else 0) with hFdef
  have hF0 : ∀ pq, 0 ≤ F pq := fun pq => by
    simp only [hFdef]
    refine mul_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact le_rfl | exact weight_nonneg_of_ferro G hβ hJ _
  have hFs : Summable F :=
    summable_mul_of_summable_norm (summable_norm_currentSum_summand G β J A)
      (summable_norm_currentSum_summand G β J ∅)
  set Gb : V → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun b pq =>
    F pq * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) a b then 1 else 0)
    with hGdef
  have hG0 : ∀ b pq, 0 ≤ Gb b pq := fun b pq =>
    mul_nonneg (hF0 pq) (by split_ifs <;> norm_num)
  have hGs : ∀ b, Summable (Gb b) := fun b =>
    Summable.of_nonneg_of_le (hG0 b) (fun pq => by
      simp only [hGdef]
      split_ifs <;> simp [hF0 pq]) hFs
  have hconn : ∀ b, sourcePairConnSum G β J A ∅ a b = ∑' pq, Gb b pq := fun b => rfl
  have hpair : sourcePairSum G β J A ∅ = ∑' pq, F pq := rfl
  simp_rw [hconn, hpair]
  rw [← Summable.tsum_finsetSum (fun b _ => hGs b)]
  refine Summable.tsum_le_tsum (fun pq => ?_) hFs (summable_sum fun b _ => hGs b)
  by_cases hp : Sharpness.sources G (ofEdgeFun G pq.1) = A
  · obtain ⟨b, hb, hab⟩ := exists_conn_of_sources G pq.1 pq.2 ha hp
    calc F pq = Gb b pq := by simp only [hGdef, hab, ↓reduceIte, mul_one]
      _ ≤ ∑ c ∈ A.erase a, Gb c pq :=
        Finset.single_le_sum (fun c _ => hG0 c pq) hb
  · have : F pq = 0 := by simp only [hFdef, hp, ↓reduceIte, zero_mul]
    rw [this]
    exact Finset.sum_nonneg fun c _ => hG0 c pq

/-- **Newman's recursion** for the ferromagnetic Ising model on a finite graph:
`⟨σ_A⟩ ≤ ∑_{b ∈ A ∖ {a}} ⟨σ_{A ∆ {a,b}}⟩ ⟨σ_a σ_b⟩`. -/
theorem newman_expectationJ_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) {a : V} (ha : a ∈ A) :
    expectationJ G β J A ≤
      ∑ b ∈ A.erase a, expectationJ G β J (A ∆ pairSrc a b) * expectationJ G β J (pairSrc a b) := by
  have hZ := Triviality.currentSum_empty_pos G β J
  have key := newman_currentSum_le G hβ hJ A ha
  simp only [current_representation]
  have hsum : (∑ b ∈ A.erase a, currentSum G β J (A ∆ pairSrc a b) / currentSum G β J ∅ *
      (currentSum G β J (pairSrc a b) / currentSum G β J ∅)) =
      (∑ b ∈ A.erase a, currentSum G β J (A ∆ pairSrc a b) * currentSum G β J (pairSrc a b)) /
        currentSum G β J ∅ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_mul_div_comm, sq]
  rw [hsum, le_div_iff₀ (pow_pos hZ 2)]
  calc currentSum G β J A / currentSum G β J ∅ * currentSum G β J ∅ ^ 2
      = currentSum G β J A * currentSum G β J ∅ := by field_simp
    _ ≤ _ := key

lemma expectationJ_nonneg_of_ferro {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) :
    0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (Triviality.currentSum_empty_pos G β J).le

end Finite

/-! ## B. Transfer to the critical free state -/

section Transfer

variable {d : ℕ}

/-- The spin-product correlation `⟨σ_A⟩` of the critical free state. -/
noncomputable def critCorr (d : ℕ) (A : Finset (Site d)) : ℝ :=
  ∫ ω, spinProd A ω ∂(critFree d)

lemma betaC_nonneg (d : ℕ) : 0 ≤ Ising.betaC d :=
  Real.sInf_nonneg fun _ hβ => hβ.1

lemma image_val_subtype {n : ℕ} {B : Finset (Site d)} (hB : B ⊆ boxFinset d n) :
    (B.subtype (· ∈ boxFinset d n)).image Subtype.val = B := by
  ext x
  simp only [Finset.mem_image, Finset.mem_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB hx⟩, hx, rfl⟩

/-- Finite-volume correlation in the free box, as an `expectationJ` on `graphS`. -/
lemma integral_freeMeasure_eq_expectationJ {n : ℕ} (β : ℝ) {B : Finset (Site d)}
    (hB : B ⊆ boxFinset d n) :
    ∫ ω, spinProd B ω ∂(freeMeasure d n β 0 : Measure (ConfigSpace (Site d))) =
      expectationJ (graphS d (boxFinset d n)) β (fun _ => 1)
        (B.subtype (· ∈ boxFinset d n)) := by
  rw [expectationJ_graphS_eq_integral_freeMeasure, image_val_subtype hB]

lemma subtype_symmDiff_pairSrc {n : ℕ} {B : Finset (Site d)} (a b : {v // v ∈ boxFinset d n}) :
    (B.subtype (· ∈ boxFinset d n)) ∆ pairSrc a b =
      (B ∆ pairSrc a.1 b.1).subtype (· ∈ boxFinset d n) := by
  ext x
  simp only [Finset.mem_subtype, Finset.mem_symmDiff, pairSrc, Finset.mem_singleton,
    Subtype.ext_iff]

lemma subtype_pairSrc {n : ℕ} (a b : {v // v ∈ boxFinset d n}) :
    pairSrc a b = (pairSrc a.1 b.1).subtype (· ∈ boxFinset d n) := by
  ext x
  simp only [Finset.mem_subtype, Finset.mem_symmDiff, pairSrc, Finset.mem_singleton,
    Subtype.ext_iff]

lemma pairSrc_subset {B : Finset (Site d)} {a b : Site d} (ha : a ∈ B) (hb : b ∈ B) :
    pairSrc a b ⊆ B := by
  intro x hx
  simp only [pairSrc, Finset.mem_symmDiff, Finset.mem_singleton] at hx
  rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption

lemma symmDiff_pairSrc_subset {B : Finset (Site d)} {a b : Site d} (ha : a ∈ B) (hb : b ∈ B) :
    B ∆ pairSrc a b ⊆ B := by
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact pairSrc_subset ha hb h

/-- Free-box correlations converge to the critical free state. -/
lemma tendsto_freeBox (B : Finset (Site d)) :
    Tendsto (fun n => ∫ ω, spinProd B ω
        ∂(freeMeasure d n (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))))
      atTop (𝓝 (critCorr d B)) :=
  freeMeasure_spinProd_tendsto (betaC_nonneg d) B

lemma eventually_subset_boxFinset (B : Finset (Site d)) :
    ∀ᶠ n in atTop, B ⊆ boxFinset d n := by
  obtain ⟨N, hN⟩ := finite_subset_box (↑B : Set (Site d)) B.finite_toSet
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  exact mem_boxFinset.mpr (box_mono d hn (hN hx))

/-- **GKS I** on the critical free state. -/
theorem critCorr_nonneg (B : Finset (Site d)) : 0 ≤ critCorr d B := by
  refine ge_of_tendsto (tendsto_freeBox B) ?_
  filter_upwards [eventually_subset_boxFinset B] with n hn
  rw [integral_freeMeasure_eq_expectationJ _ hn]
  exact expectationJ_nonneg_of_ferro _ (betaC_nonneg d) (fun _ _ => zero_le_one) _

/-- Odd correlations of the critical free state vanish (spin flip). -/
theorem critCorr_odd {B : Finset (Site d)} (hB : Odd B.card) : critCorr d B = 0 := by
  refine tendsto_nhds_unique (tendsto_freeBox B) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_subset_boxFinset B] with n hn
  rw [integral_freeMeasure_eq_expectationJ _ hn, agf_expectationJ_odd]
  rwa [Finset.card_subtype, Finset.filter_true_of_mem hn]

lemma critCorr_empty : critCorr d ∅ = 1 := by
  simp [critCorr, spinProd]

/-- **Newman's recursion on the critical free state.** -/
theorem newman_critFree_le (B : Finset (Site d)) {a : Site d} (ha : a ∈ B) :
    critCorr d B ≤
      ∑ b ∈ B.erase a, critCorr d (B ∆ pairSrc a b) * critCorr d (pairSrc a b) := by
  refine le_of_tendsto_of_tendsto (tendsto_freeBox B)
    (tendsto_finsetSum _ fun b _ => (tendsto_freeBox _).mul (tendsto_freeBox _)) ?_
  filter_upwards [eventually_subset_boxFinset B] with n hn
  have hb : ∀ b ∈ B, b ∈ boxFinset d n := fun b hb => hn hb
  set a' : {v // v ∈ boxFinset d n} := ⟨a, hb a ha⟩
  have hfin := newman_expectationJ_le (graphS d (boxFinset d n)) (betaC_nonneg d)
    (fun _ _ => zero_le_one) (B.subtype (· ∈ boxFinset d n)) (a := a')
    (Finset.mem_subtype.mpr ha)
  rw [integral_freeMeasure_eq_expectationJ _ hn]
  refine hfin.trans (le_of_eq ?_)
  have himg : ((B.subtype (· ∈ boxFinset d n)).erase a').map (Function.Embedding.subtype _) =
      B.erase a := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_subtype,
      Function.Embedding.coe_subtype, ne_eq]
    constructor
    · rintro ⟨y, ⟨hya, hyB⟩, rfl⟩
      exact ⟨fun h => hya (Subtype.ext h), hyB⟩
    · rintro ⟨hxa, hxB⟩
      exact ⟨⟨x, hb x hxB⟩, ⟨fun h => hxa (congrArg Subtype.val h), hxB⟩, rfl⟩
  rw [← himg, Finset.sum_map]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyB : y.1 ∈ B := (Finset.mem_subtype.mp (Finset.mem_of_mem_erase hy))
  simp only [Function.Embedding.coe_subtype]
  rw [integral_freeMeasure_eq_expectationJ _ ((symmDiff_pairSrc_subset ha hyB).trans hn),
    integral_freeMeasure_eq_expectationJ _ ((pairSrc_subset ha hyB).trans hn),
    subtype_symmDiff_pairSrc, subtype_pairSrc]

lemma card_symmDiff_pairSrc {B : Finset (Site d)} {a b : Site d} (ha : a ∈ B) (hb : b ∈ B.erase a) :
    (B ∆ pairSrc a b).card + 2 = B.card := by
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hbB : b ∈ B := Finset.mem_of_mem_erase hb
  have hsd : B ∆ pairSrc a b = (B.erase a).erase b := by
    rw [pairSrc_of_ne hba.symm]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (⟨hx, hne⟩ | ⟨hx, hnB⟩)
      · push Not at hne; exact ⟨hne.2, hne.1, hx⟩
      · rcases hx with rfl | rfl <;> contradiction
    · rintro ⟨hxb, hxa, hx⟩
      exact Or.inl ⟨hx, by push Not; exact ⟨hxa, hxb⟩⟩
  rw [hsd, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
  have : 2 ≤ B.card := by
    have h1 : 0 < (B.erase a).card := Finset.card_pos.mpr ⟨b, hb⟩
    rw [Finset.card_erase_of_mem ha] at h1
    omega
  omega

lemma doubleFactorial_succ_eq (k : ℕ) : (k + 1).doubleFactorial = (k + 1) * (k - 1).doubleFactorial := by
  rcases k with _ | k
  · rfl
  · simp

/-- **Gaussian (Wick) upper bound on the critical free state**: if every two-point function of
distinct sites of `B` is `≤ M`, then `⟨σ_B⟩ ≤ (|B| - 1)!! M^{|B|/2}`. -/
theorem critCorr_le_wick (M : ℝ) :
    ∀ B : Finset (Site d), (∀ x ∈ B, ∀ y ∈ B, x ≠ y → critCorr d (pairSrc x y) ≤ M) →
      critCorr d B ≤ ((B.card - 1).doubleFactorial : ℝ) * M ^ (B.card / 2) := by
  intro B
  induction hk : B.card using Nat.strong_induction_on generalizing B with
  | _ k ih =>
  intro hM
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · rw [Finset.card_eq_zero.mp hk, critCorr_empty]; simp
    · rw [critCorr_odd (by rw [hk]; exact odd_one)]; simp
  · obtain ⟨a, ha⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b₀, hb₀⟩ : (B.erase a).Nonempty := by
      apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem ha]; omega
    have hM0 : 0 ≤ M := (critCorr_nonneg _).trans
      (hM a ha b₀ (Finset.mem_of_mem_erase hb₀) (Finset.ne_of_mem_erase hb₀).symm)
    rcases Nat.even_or_odd k with hev | hodd
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      refine (newman_critFree_le B ha).trans ?_
      have hterm : ∀ b ∈ B.erase a, critCorr d (B ∆ pairSrc a b) * critCorr d (pairSrc a b) ≤
          ((r - 1).doubleFactorial : ℝ) * M ^ (r / 2) * M := by
        intro b hb
        have hcard : (B ∆ pairSrc a b).card = r := by
          have := card_symmDiff_pairSrc ha hb; omega
        have hsub := symmDiff_pairSrc_subset ha (Finset.mem_of_mem_erase hb)
        have hIH := ih r (by omega) (B ∆ pairSrc a b) hcard
          (fun x hx y hy hxy => hM x (hsub hx) y (hsub hy) hxy)
        exact mul_le_mul hIH (hM a ha b (Finset.mem_of_mem_erase hb)
          (Finset.ne_of_mem_erase hb).symm) (critCorr_nonneg _)
          (mul_nonneg (by positivity) (pow_nonneg hM0 _))
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_erase_of_mem ha, hk, nsmul_eq_mul]
      have hr : (r + 2) / 2 = r / 2 + 1 := by omega
      rw [hr, pow_succ, show r + 2 - 1 = r + 1 by omega, doubleFactorial_succ_eq]
      push_cast
      ring
    · rw [critCorr_odd (by rw [hk]; exact hodd)]
      positivity

end Transfer

/-! ## C. The indexed form consumed by `SepUniformBound` -/

section Indexed

variable {d : ℕ}

/-- The sites occurring an odd number of times in `X`. -/
noncomputable def oddSites {k : ℕ} (X : Fin k → Site d) : Finset (Site d) :=
  (Finset.univ.image X).filter fun x => Odd (Finset.univ.filter fun i => X i = x).card

lemma spin_pow_eq (ω : ConfigSpace (Site d)) (x : Site d) (c : ℕ) :
    spin ω x ^ c = if Odd c then spin ω x else 1 := by
  have h2 : spin ω x ^ 2 = 1 := by rw [sq]; exact spin_sq_eq_one ω x
  split_ifs with hc
  · obtain ⟨j, rfl⟩ := hc
    rw [pow_succ, pow_mul, h2, one_pow, one_mul]
  · obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp hc
    rw [← two_mul, pow_mul, h2, one_pow]

lemma prod_spin_eq_spinProd_oddSites {k : ℕ} (X : Fin k → Site d) (ω : ConfigSpace (Site d)) :
    ∏ i, spin ω (X i) = spinProd (oddSites X) ω := by
  classical
  rw [Finset.prod_comp (fun x => spin ω x) X]
  simp_rw [spin_pow_eq]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rfl

lemma spinCorr_eq_critCorr {k : ℕ} (X : Fin k → Site d) :
    spinCorr d k X = critCorr d (oddSites X) := by
  simp only [spinCorr, critCorr, prod_spin_eq_spinProd_oddSites]

lemma card_oddSites_le {k : ℕ} (X : Fin k → Site d) : (oddSites X).card ≤ k :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

lemma even_card_oddSites_iff {k : ℕ} (X : Fin k → Site d) :
    Even (oddSites X).card ↔ Even k := by
  classical
  have hk : k = ∑ x ∈ Finset.univ.image X, (Finset.univ.filter fun i => X i = x).card := by
    have := Finset.card_eq_sum_card_image X (Finset.univ : Finset (Fin k))
    simpa using this
  conv_rhs => rw [hk]
  rw [Finset.even_sum_iff_even_card_odd]
  rfl

lemma oddSites_eq_image_of_injective {k : ℕ} {X : Fin k → Site d} (hX : Function.Injective X) :
    (oddSites X).card = k := by
  classical
  have : oddSites X = Finset.univ.image X := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have : (Finset.univ.filter fun j => X j = X i) = {i} := by
      ext j; simp [hX.eq_iff]
    rw [this, Finset.card_singleton]; exact odd_one
  rw [this, Finset.card_image_of_injective _ hX, Finset.card_univ, Fintype.card_fin]

lemma spinCorr_two (x y : Site d) : spinCorr d 2 ![x, y] = critCorr d (pairSrc x y) := by
  simp only [spinCorr, critCorr, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    spinProd_pairSrc]

lemma doubleFactorial_mono_two (j r : ℕ) : (j - 1).doubleFactorial ≤ (j + 2 * r - 1).doubleFactorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    refine ih.trans ?_
    rcases Nat.eq_zero_or_pos (j + 2 * r) with h0 | hpos
    · rw [h0, show j + 2 * (r + 1) - 1 = 1 by omega]; decide
    · rw [show j + 2 * (r + 1) - 1 = (j + 2 * r - 1) + 2 by omega, Nat.doubleFactorial_add_two]
      exact Nat.le_mul_of_pos_left _ (by omega)

/-- The Gaussian moment bound in the form consumed by `SepUniformBound`
(agreed with the thread "Prove uniform density bound for 3D Ising", 12-24). -/
def GaussianMomentBound (d : ℕ) : Prop :=
  (∀ (k : ℕ) (X : Fin k → Site d), Odd k → spinCorr d k X = 0) ∧
  ∀ (k : ℕ) (X : Fin k → Site d) (M : ℝ),
    (∀ a b, a ≠ b → spinCorr d 2 ![X a, X b] ≤ M) →
    |spinCorr d k X| ≤ ((k - 1).doubleFactorial : ℝ) * M ^ (k / 2)

/-- **Gaussian upper bound for the critical free Ising state, every order.** -/
theorem gaussianMomentBound (d : ℕ) : GaussianMomentBound d := by
  refine ⟨fun k X hk => ?_, fun k X M hM => ?_⟩
  · rw [spinCorr_eq_critCorr]
    refine critCorr_odd ?_
    rw [← Nat.not_even_iff_odd, even_card_oddSites_iff, Nat.not_even_iff_odd]; exact hk
  · rw [spinCorr_eq_critCorr, abs_of_nonneg (critCorr_nonneg _)]
    set B := oddSites X
    have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → critCorr d (pairSrc x y) ≤ M := by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
      have hij : i ≠ j := fun h => hxy (by rw [h])
      rw [← spinCorr_two]; exact hM i j hij
    refine (critCorr_le_wick M B hpair).trans ?_
    have hle : B.card ≤ k := card_oddSites_le X
    have hpar : Even B.card ↔ Even k := even_card_oddSites_iff X
    obtain ⟨r, hr⟩ : ∃ r, k = B.card + 2 * r := by
      refine ⟨(k - B.card) / 2, ?_⟩
      rcases Nat.even_or_odd k with hk | hk
      · have hB : Even B.card := hpar.mpr hk
        obtain ⟨u, hu⟩ := hk; obtain ⟨v, hv⟩ := hB; omega
      · have hB : Odd B.card := by
          rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]; exact hk
        obtain ⟨u, hu⟩ := hk; obtain ⟨v, hv⟩ := hB; omega
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0; rw [hr]; simp
    · -- a repeated site: `M ≥ ⟨σ_x²⟩ = 1`
      have hninj : ¬ Function.Injective X := fun hX => by
        have : B.card = k := oddSites_eq_image_of_injective hX
        omega
      obtain ⟨i, j, hXij, hij⟩ : ∃ i j, X i = X j ∧ i ≠ j := by
        by_contra h; push Not at h
        exact hninj fun i j hij => h i j hij
      have hM1 : 1 ≤ M := by
        have := hM i j hij
        rwa [spinCorr_two, hXij, pairSrc_self, critCorr_empty] at this
      have hdf : ((B.card - 1).doubleFactorial : ℝ) ≤ ((k - 1).doubleFactorial : ℝ) := by
        rw [hr]; exact_mod_cast doubleFactorial_mono_two B.card r
      have hpow : M ^ (B.card / 2) ≤ M ^ (k / 2) :=
        pow_le_pow_right₀ hM1 (Nat.div_le_div_right hle)
      exact mul_le_mul hdf hpow (by positivity) (by positivity)

end Indexed

end StatMech.Ising.Scaling.Transfer
