/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLimit
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3Perm6Bound3

/-!
# Newman's Inequality for Smeared Critical Ising Spins

Let `E` be the critical free state on continuous functions of the spins, and let `ψ c` be
nonnegative finite combinations of spins (`spinCone`). Then for every finite index type

* `critE_mul_prod_nonneg`: `0 ≤ E[σ_x σ_y ∏ ψ_c]` and `0 ≤ E[∏ ψ_c]` (Griffiths I);
* `critE_pair_mul_le`: `E[σ_x σ_y] E[∏ ψ_c] ≤ E[σ_x σ_y ∏ ψ_c]` (Griffiths II);
* `critE_newman`: `E[σ_x ∏ ψ_c] ≤ ∑_a E[σ_x ψ_a] E[∏_{c ≠ a} ψ_c]` (Newman).

The spins may be repeated. Each inequality is multilinear in `ψ`, so it follows from the case where
every `ψ c` is one spin (`cone_induct`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Contact

open MeasureTheory Filter Topology Finset
open scoped symmDiff NNReal
open StatMech.Lattice StatMech.Sharpness StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- Continuous functions of the spins. -/
abbrev SpinAlg (d : ℕ) := C(ConfigSpace (Site d), ℝ)

/-- The spin at `x`. -/
noncomputable def spinCM (x : Site d) : SpinAlg d := ⟨fun ω => spin ω x, continuous_spin_apply x⟩

/-- The critical free expectation as a linear form. -/
noncomputable def critE (d : ℕ) : SpinAlg d →ₗ[ℝ] ℝ where
  toFun F := ∫ ω, F ω ∂(critFree d)
  map_add' F G := integral_add (integrable_of_continuous F.continuous)
    (integrable_of_continuous G.continuous)
  map_smul' r F := by simp [integral_const_mul]

lemma critE_apply (F : SpinAlg d) : critE d F = ∫ ω, F ω ∂(critFree d) := rfl

/-- Nonnegative finite combinations of spins. -/
noncomputable def spinCone (d : ℕ) : Submodule ℝ≥0 (SpinAlg d) :=
  Submodule.span ℝ≥0 (Set.range spinCM)

lemma spinCM_mem (x : Site d) : spinCM x ∈ spinCone d := Submodule.subset_span ⟨x, rfl⟩

/-! ## Products of spins -/

lemma spinCM_mul_self (x : Site d) : spinCM x * spinCM x = 1 := by
  ext ω; exact spin_sq_eq_one ω x

lemma spinProdCM_mul (A B : Finset (Site d)) :
    spinProdCM A * spinProdCM B = spinProdCM (A ∆ B) := by
  ext ω; exact spinProd_mul_spinProd A B ω

lemma spinProdCM_singleton (x : Site d) : spinProdCM {x} = spinCM x := by
  ext ω; simp [spinProdCM, spinCM, spinProd]

lemma spinProdCM_empty : spinProdCM (∅ : Finset (Site d)) = 1 := by
  ext ω; simp [spinProdCM, spinProd]

lemma critE_spinProdCM (A : Finset (Site d)) : critE d (spinProdCM A) = critCorr d A := rfl

/-- A product of spins, repetitions allowed, is `σ_B` for a set `B` of the sites involved. -/
lemma exists_prod_spinCM {ι : Type*} (S : Finset ι) (X : ι → Site d) :
    ∃ B : Finset (Site d), (∀ x ∈ B, ∃ c ∈ S, X c = x) ∧ ∏ c ∈ S, spinCM (X c) = spinProdCM B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [spinProdCM_empty]⟩
  | insert a S ha ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨{X a} ∆ B, fun x hx => ?_, ?_⟩
    · rcases Finset.mem_symmDiff.mp hx with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨a, mem_insert_self _ _, (Finset.mem_singleton.mp h1).symm⟩
      · obtain ⟨c, hc, hcx⟩ := hB x h1
        exact ⟨c, mem_insert_of_mem hc, hcx⟩
    · rw [prod_insert ha, h, ← spinProdCM_singleton, spinProdCM_mul]

/-- **Griffiths II on the critical free state.** -/
theorem critCorr_mul_le (A B : Finset (Site d)) :
    critCorr d A * critCorr d B ≤ critCorr d (A ∆ B) := by
  refine le_of_tendsto_of_tendsto ((tendsto_freeBox A).mul (tendsto_freeBox B))
    (tendsto_freeBox (A ∆ B)) ?_
  filter_upwards [eventually_subset_boxFinset A, eventually_subset_boxFinset B] with n hA hB
  have hAB : A ∆ B ⊆ boxFinset d n := fun x hx => by
    rcases Finset.mem_symmDiff.mp hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact hA h
    · exact hB h
  rw [integral_freeMeasure_eq_expectationJ _ hA, integral_freeMeasure_eq_expectationJ _ hB,
    integral_freeMeasure_eq_expectationJ _ hAB]
  refine (k3b_gks2 (graphS d (boxFinset d n)) (betaC_nonneg d) (fun _ _ => zero_le_one) _ _).trans
    (le_of_eq ?_)
  congr 1
  ext x
  simp only [Finset.mem_subtype, Finset.mem_symmDiff]

/-! ## Multilinear induction over the cone of spins -/

/-- A quantity that is linear in each slot and nonnegative on spins is nonnegative on the cone. -/
theorem cone_induct {ι : Type*} [Finite ι] [DecidableEq ι] (Q : (ι → SpinAlg d) → ℝ)
    (hlin : ∀ ψ a, ∃ L : SpinAlg d →ₗ[ℝ] ℝ, ∀ v, Q (Function.update ψ a v) = L v)
    (hbase : ∀ X : ι → Site d, 0 ≤ Q fun c => spinCM (X c)) {ψ : ι → SpinAlg d}
    (hψ : ∀ c, ψ c ∈ spinCone d) : 0 ≤ Q ψ := by
  have := Fintype.ofFinite ι
  suffices H : ∀ T : Finset ι, ∀ ψ : ι → SpinAlg d, (∀ c ∈ T, ψ c ∈ spinCone d) →
      (∀ c ∉ T, ψ c ∈ Set.range (spinCM (d := d))) → 0 ≤ Q ψ from
    H univ ψ (fun c _ => hψ c) fun c hc => absurd (mem_univ c) hc
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro ψ _ h
    choose X hX using fun c => h c (Finset.notMem_empty c)
    have : ψ = fun c => spinCM (X c) := funext fun c => (hX c).symm
    rw [this]; exact hbase X
  | insert a T ha ih =>
    intro ψ h1 h2
    obtain ⟨L, hL⟩ := hlin ψ a
    have key : ∀ v ∈ spinCone d, 0 ≤ L v := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        rw [← hL v]
        refine ih _ (fun c hc => ?_) fun c hc => ?_
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hc ha)]
          exact h1 c (mem_insert_of_mem hc)
        · rcases eq_or_ne c a with rfl | hca
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hca]
            exact h2 c fun h => (mem_insert.mp h).elim hca hc
      | zero => simp
      | add u v _ _ hu hv => rw [map_add]; exact add_nonneg hu hv
      | smul r v _ hv =>
        have : (r • v : SpinAlg d) = (r : ℝ) • v := rfl
        rw [this, map_smul]; exact mul_nonneg r.2 hv
    have := key _ (h1 a (mem_insert_self a T))
    rwa [← hL, Function.update_eq_self] at this

section Fin

variable {ι : Type*} [DecidableEq ι]

lemma prod_update_slot (S : Finset ι) (ψ : ι → SpinAlg d) (a : ι) (v : SpinAlg d) (ha : a ∈ S) :
    ∏ c ∈ S, Function.update ψ a v c = v * ∏ c ∈ S.erase a, ψ c := by
  rw [← mul_prod_erase S _ ha, Function.update_self]
  congr 1
  exact prod_congr rfl fun c hc => Function.update_of_ne (ne_of_mem_erase hc) _ _

lemma prod_update_slot' (S : Finset ι) (ψ : ι → SpinAlg d) (a : ι) (v : SpinAlg d) (ha : a ∉ S) :
    ∏ c ∈ S, Function.update ψ a v c = ∏ c ∈ S, ψ c :=
  prod_congr rfl fun _ hc => Function.update_of_ne (ne_of_mem_of_not_mem hc ha) _ _

/-- `v ↦ E[F v G]`. -/
noncomputable def sandwich (F G : SpinAlg d) : SpinAlg d →ₗ[ℝ] ℝ :=
  critE d ∘ₗ LinearMap.mulLeft ℝ F ∘ₗ LinearMap.mulRight ℝ G

lemma sandwich_apply (F G v : SpinAlg d) : sandwich F G v = critE d (F * (v * G)) := rfl

variable [Fintype ι]

omit [DecidableEq ι] in
/-- **Griffiths I**, smeared. -/
theorem critE_mul_prod_nonneg (A : Finset (Site d)) {ψ : ι → SpinAlg d}
    (hψ : ∀ c, ψ c ∈ spinCone d) : 0 ≤ critE d (spinProdCM A * ∏ c, ψ c) := by
  classical
  refine cone_induct (fun ψ => critE d (spinProdCM A * ∏ c, ψ c)) (fun ψ a => ?_) (fun X => ?_) hψ
  · exact ⟨sandwich (spinProdCM A) (∏ c ∈ univ.erase a, ψ c), fun v => by
      rw [prod_update_slot _ _ _ _ (mem_univ a), sandwich_apply]⟩
  · obtain ⟨B, -, hB⟩ := exists_prod_spinCM univ X
    simp only [hB, spinProdCM_mul, critE_spinProdCM]
    exact critCorr_nonneg _

omit [DecidableEq ι] in
theorem critE_prod_nonneg {ψ : ι → SpinAlg d} (hψ : ∀ c, ψ c ∈ spinCone d) :
    0 ≤ critE d (∏ c, ψ c) := by
  simpa [spinProdCM_empty] using critE_mul_prod_nonneg ∅ hψ

omit [DecidableEq ι] in
/-- **Griffiths II**, smeared. -/
theorem critE_mul_le (A : Finset (Site d)) {ψ : ι → SpinAlg d} (hψ : ∀ c, ψ c ∈ spinCone d) :
    critE d (spinProdCM A) * critE d (∏ c, ψ c) ≤ critE d (spinProdCM A * ∏ c, ψ c) := by
  classical
  rw [← sub_nonneg]
  refine cone_induct (fun ψ => critE d (spinProdCM A * ∏ c, ψ c) -
    critE d (spinProdCM A) * critE d (∏ c, ψ c)) (fun ψ a => ?_) (fun X => ?_) hψ
  · refine ⟨sandwich (spinProdCM A) (∏ c ∈ univ.erase a, ψ c) -
      critE d (spinProdCM A) • sandwich 1 (∏ c ∈ univ.erase a, ψ c), fun v => ?_⟩
    simp only [prod_update_slot _ _ _ _ (mem_univ a), LinearMap.sub_apply, LinearMap.smul_apply,
      sandwich_apply, one_mul, smul_eq_mul]
  · obtain ⟨B, -, hB⟩ := exists_prod_spinCM univ X
    simp only [hB, spinProdCM_mul, critE_spinProdCM]
    exact sub_nonneg.mpr (critCorr_mul_le _ _)

/-- Newman's inequality for spins, repetitions allowed. -/
lemma critE_newman_spin (x : Site d) (X : ι → Site d) :
    critE d (spinCM x * ∏ c, spinCM (X c)) ≤
      ∑ a, critE d (spinCM x * spinCM (X a)) * critE d (∏ c ∈ univ.erase a, spinCM (X c)) := by
  have hpair : ∀ u v : Site d, spinCM u * spinCM v = spinProdCM (pairSrc u v) := fun u v => by
    rw [← spinProdCM_singleton, ← spinProdCM_singleton, spinProdCM_mul]; rfl
  have hterm : ∀ a, 0 ≤ critE d (spinCM x * spinCM (X a)) *
      critE d (∏ c ∈ univ.erase a, spinCM (X c)) := fun a => by
    obtain ⟨B, -, hB⟩ := exists_prod_spinCM (univ.erase a) X
    rw [hB, hpair, critE_spinProdCM, critE_spinProdCM]
    exact mul_nonneg (critCorr_nonneg _) (critCorr_nonneg _)
  by_cases hx : ∃ a, X a = x
  · obtain ⟨a, rfl⟩ := hx
    refine le_trans (le_of_eq ?_) (single_le_sum (fun a _ => hterm a) (mem_univ a))
    rw [← mul_prod_erase univ _ (mem_univ a), ← mul_assoc, spinCM_mul_self, one_mul]
    have : critE d (1 : SpinAlg d) = 1 := by
      rw [← spinProdCM_empty, critE_spinProdCM, critCorr_empty]
    rw [this, one_mul]
  · obtain ⟨B, hBX, hB⟩ := exists_prod_spinCM univ X
    have hxB : x ∉ B := fun h => hx ((hBX x h).imp fun c hc => hc.2)
    have hins : insert x B = {x} ∆ B := by
      ext z; simp only [mem_insert, Finset.mem_symmDiff, mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, hxB⟩
        · exact Or.inr ⟨h, fun hz => hxB (hz ▸ h)⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
    rw [hB, ← spinProdCM_singleton x, spinProdCM_mul, critE_spinProdCM, ← hins]
    refine (newman_critFree_le _ (mem_insert_self x B)).trans ?_
    rw [erase_insert hxB]
    have hch : ∀ b : B, ∃ c, X c = b.1 := fun b => (hBX b.1 b.2).imp fun c hc => hc.2
    choose g hg using hch
    have hginj : Function.Injective g := fun b b' h => Subtype.ext (by rw [← hg b, ← hg b', h])
    rw [← Finset.sum_coe_sort B]
    have hval : ∀ b : B, critCorr d (insert x B ∆ pairSrc x b.1) * critCorr d (pairSrc x b.1) =
        critE d (spinProdCM {x} * spinCM (X (g b))) *
          critE d (∏ c ∈ univ.erase (g b), spinCM (X c)) := by
      intro b
      rw [mul_comm, spinProdCM_singleton, hpair, critE_spinProdCM, hg b]
      congr 1
      rw [← critE_spinProdCM, ← spinProdCM_mul, hins, ← spinProdCM_mul, ← hB, ← hpair,
        spinProdCM_singleton, ← mul_prod_erase univ _ (mem_univ (g b)), hg b]
      congr 1
      calc spinCM x * (spinCM b.1 * ∏ c ∈ univ.erase (g b), spinCM (X c)) *
            (spinCM x * spinCM b.1)
          = (spinCM x * spinCM x) * (spinCM b.1 * spinCM b.1) *
              ∏ c ∈ univ.erase (g b), spinCM (X c) := by ring
        _ = _ := by rw [spinCM_mul_self, spinCM_mul_self, one_mul, one_mul]
    rw [sum_congr rfl fun b _ => hval b, spinProdCM_singleton,
      ← Finset.sum_image (f := fun a => critE d (spinCM x * spinCM (X a)) *
        critE d (∏ c ∈ univ.erase a, spinCM (X c))) fun b _ b' _ h => hginj h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hterm a

/-- **Newman's inequality**, smeared. -/
theorem critE_newman (x : Site d) {ψ : ι → SpinAlg d} (hψ : ∀ c, ψ c ∈ spinCone d) :
    critE d (spinCM x * ∏ c, ψ c) ≤
      ∑ a, critE d (spinCM x * ψ a) * critE d (∏ c ∈ univ.erase a, ψ c) := by
  rw [← sub_nonneg]
  refine cone_induct (fun ψ => (∑ a, critE d (spinCM x * ψ a) *
    critE d (∏ c ∈ univ.erase a, ψ c)) - critE d (spinCM x * ∏ c, ψ c)) (fun ψ a => ?_)
    (fun X => ?_) hψ
  swap
  · have h := critE_newman_spin x X
    beta_reduce
    rw [sub_nonneg]
    exact h
  suffices H : ∀ v, (∑ b, critE d (spinCM x * Function.update ψ a v b) *
      critE d (∏ c ∈ univ.erase b, Function.update ψ a v c)) -
        critE d (spinCM x * ∏ c, Function.update ψ a v c) =
      critE d (∏ c ∈ univ.erase a, ψ c) * critE d (spinCM x * v) +
        ∑ b ∈ univ.erase a, critE d (spinCM x * ψ b) *
          critE d (v * ∏ c ∈ (univ.erase b).erase a, ψ c) -
        critE d (spinCM x * (v * ∏ c ∈ univ.erase a, ψ c)) by
    have hsub : ∀ s t : ℝ, Sub.sub s t = s - t := fun _ _ => rfl
    refine ⟨{ toFun := _, map_add' := fun u v => ?_, map_smul' := fun r v => ?_ }, H⟩
    · simp only [mul_add, add_mul, map_add, sum_add_distrib, hsub]; ring
    · simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, RingHom.id_apply,
        mul_left_comm _ r, ← mul_sum, hsub]
      ring
  intro v
  have h0 : critE d (spinCM x * Function.update ψ a v a) *
      critE d (∏ c ∈ univ.erase a, Function.update ψ a v c) =
      critE d (∏ c ∈ univ.erase a, ψ c) * critE d (spinCM x * v) := by
    rw [Function.update_self, prod_update_slot' _ _ _ _ (notMem_erase a _), mul_comm]
  have h1 : ∀ b ∈ univ.erase a, critE d (spinCM x * Function.update ψ a v b) *
      critE d (∏ c ∈ univ.erase b, Function.update ψ a v c) =
      critE d (spinCM x * ψ b) * critE d (v * ∏ c ∈ (univ.erase b).erase a, ψ c) := by
    intro b hb
    have hba := ne_of_mem_erase hb
    rw [Function.update_of_ne hba, prod_update_slot _ _ _ _ (mem_erase.mpr ⟨hba.symm, mem_univ a⟩)]
  have h2 : ∏ c, Function.update ψ a v c = v * ∏ c ∈ univ.erase a, ψ c :=
    prod_update_slot univ ψ a v (mem_univ a)
  have h3 : ∑ b, critE d (spinCM x * Function.update ψ a v b) *
      critE d (∏ c ∈ univ.erase b, Function.update ψ a v c) =
      critE d (∏ c ∈ univ.erase a, ψ c) * critE d (spinCM x * v) +
        ∑ b ∈ univ.erase a, critE d (spinCM x * ψ b) *
          critE d (v * ∏ c ∈ (univ.erase b).erase a, ψ c) := by
    rw [← add_sum_erase univ _ (mem_univ a), h0, sum_congr rfl h1]
  rw [h2, h3]

end Fin

end StatMech.Ising.Scaling.Contact
