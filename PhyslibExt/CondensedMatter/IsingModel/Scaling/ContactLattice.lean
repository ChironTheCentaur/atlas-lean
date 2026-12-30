/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactNewman

/-!
# Critical Ising Moments near Coinciding Points

`confSum n F = N^{-k} ∑_X F(X/n) ⟨∏ σ_{X_c}⟩` pairs the `k`-point function at scale `n` with a test
`F` on configurations; for a product test it is the smeared moment `⟨∏ Φ_n(f_c)⟩`
(`confSum_prod`). The main estimate (`exists_contact_bound`): for nonnegative tests `f_c` supported
in a cube and `0 ≤ g ≤ 1` supported in `|u - v| ≤ η`,

`0 ≤ confSum(g(x_i, x_j) ∏ f_c) - confSum(g f_i f_j) ⟨∏_{c ≠ i, j} Φ_n(f_c)⟩ ≤ K (2 η + 1/n)^d`

with `K` independent of `n`, `g` and `η`. The lower bound is Griffiths' second inequality, the upper
bound is Newman's inequality used twice. So the mass of the moments on `x_i = x_j` factorizes.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Contact

open MeasureTheory Filter Topology Finset
open scoped symmDiff NNReal
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer

variable {d : ℕ} {ι : Type*} [DecidableEq ι]

/-! ## Newman's inequality on finite sets of slots -/

lemma critE_newman_finset (S : Finset ι) (x : Site d) {ψ : ι → SpinAlg d}
    (hψ : ∀ c ∈ S, ψ c ∈ spinCone d) :
    critE d (spinCM x * ∏ c ∈ S, ψ c) ≤
      ∑ a ∈ S, critE d (spinCM x * ψ a) * critE d (∏ c ∈ S.erase a, ψ c) := by
  have h := critE_newman x (ψ := fun c : S => ψ c) fun c => hψ c c.2
  rw [Finset.prod_coe_sort S ψ] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort S]
  refine sum_congr rfl fun a _ => ?_
  congr 2
  have e : S.erase a = (univ.erase a).map (Function.Embedding.subtype (· ∈ S)) := by
    ext c
    simp only [mem_erase, Finset.mem_map, mem_univ, and_true, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨c, h2⟩, fun h => h1 (congrArg Subtype.val h), rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨fun h => hb (Subtype.ext h), b.2⟩
  rw [e, prod_map]
  rfl

omit [DecidableEq ι] in
lemma critE_prod_nonneg_finset (S : Finset ι) {ψ : ι → SpinAlg d}
    (hψ : ∀ c ∈ S, ψ c ∈ spinCone d) : 0 ≤ critE d (∏ c ∈ S, ψ c) := by
  have h := critE_prod_nonneg (ψ := fun c : S => ψ c) fun c => hψ c c.2
  rwa [Finset.prod_coe_sort S ψ] at h

lemma pair_eq (x y : Site d) : spinCM x * spinCM y = spinProdCM ({x} ∆ {y}) := by
  rw [← spinProdCM_mul, spinProdCM_singleton, spinProdCM_singleton]

omit [DecidableEq ι] in
lemma critE_pair_ge (S : Finset ι) (x y : Site d) {ψ : ι → SpinAlg d}
    (hψ : ∀ c ∈ S, ψ c ∈ spinCone d) :
    critE d (spinCM x * spinCM y) * critE d (∏ c ∈ S, ψ c) ≤
      critE d (spinCM x * spinCM y * ∏ c ∈ S, ψ c) := by
  have h := critE_mul_le ({x} ∆ {y}) (ψ := fun c : S => ψ c) fun c => hψ c c.2
  rwa [Finset.prod_coe_sort S ψ, ← pair_eq] at h

/-- Newman's inequality for two marked spins. -/
lemma critE_pair_le (S : Finset ι) (x y : Site d) {ψ : ι → SpinAlg d}
    (hψ : ∀ c ∈ S, ψ c ∈ spinCone d) :
    critE d (spinCM x * spinCM y * ∏ c ∈ S, ψ c) ≤
      critE d (spinCM x * spinCM y) * critE d (∏ c ∈ S, ψ c) +
        ∑ a ∈ S, critE d (spinCM x * ψ a) *
          ∑ b ∈ S.erase a, critE d (spinCM y * ψ b) *
            critE d (∏ c ∈ (S.erase a).erase b, ψ c) := by
  let ψ' : Option ι → SpinAlg d := fun o => o.elim (spinCM y) ψ
  have hψ' : ∀ o ∈ insertNone S, ψ' o ∈ spinCone d := by
    rintro (_ | c) ho
    · exact spinCM_mem y
    · exact hψ c (some_mem_insertNone.mp ho)
  have h := critE_newman_finset (insertNone S) x hψ'
  rw [prod_insertNone, sum_insertNone] at h
  have e0 : (insertNone S).erase none = S.map Function.Embedding.some := by
    ext (_ | c) <;> simp
  have e1 : ∀ a, (insertNone S).erase (some a) = insertNone (S.erase a) := fun a => by
    ext (_ | c) <;> simp
  rw [e0, prod_map] at h
  simp only [e1, prod_insertNone] at h
  rw [mul_assoc]
  refine h.trans (add_le_add le_rfl (sum_le_sum fun a ha => ?_))
  refine mul_le_mul_of_nonneg_left (critE_newman_finset (S.erase a) y fun c hc =>
    hψ c (mem_of_mem_erase hc)) ?_
  have := critE_prod_nonneg_finset (ψ := ![spinCM x, ψ a]) (univ : Finset (Fin 2)) fun c _ => by
    fin_cases c
    · exact spinCM_mem x
    · exact hψ a ha
  simpa [ψ'] using this

/-! ## The smeared fields -/

/-- The rescaled field `Φ_n^A(f)` as a continuous function of the spins. -/
noncomputable def fld (A n : ℕ) (f : (Fin d → ℝ) → ℝ) : SpinAlg d :=
  ∑ z ∈ symBox d (A * n), (f (scalePt n z) / fieldNorm d n) • spinCM z

lemma fld_apply (A n : ℕ) (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    fld A n f ω = latticeField d A n f ω := by
  simp only [fld, latticeField, rescaledSum, latticeWeighted, testWeights, sum_div,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun z _ => by simp only [spinCM, ContinuousMap.coe_mk]; ring

lemma fld_mem {A n : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) : fld A n f ∈ spinCone d := by
  refine Submodule.sum_mem _ fun z _ => ?_
  have h0 : 0 ≤ f (scalePt n z) / fieldNorm d n := div_nonneg (hf _) (Real.sqrt_nonneg _)
  exact Submodule.smul_mem _ (⟨_, h0⟩ : ℝ≥0) (spinCM_mem z)

lemma critE_pair (hd : 2 < d) (x y : Site d) : critE d (spinCM x * spinCM y) = critG d (x - y) :=
  (criticalTwoPoint_eq_integral hd x y).symm

lemma pow_fieldNorm_sq (n : ℕ) : fieldNorm d n ^ 2 = (n : ℝ) ^ d * boxSum (critG d) n :=
  Real.sq_sqrt (mul_nonneg (by positivity) (by
    unfold boxSum
    exact sum_nonneg fun x _ => freePhysTwoPoint_nonneg (betaC_nonneg d) x))

/-- The constant of `critE_spin_fld_le`. -/
noncomputable def spinFldConst (d A : ℕ) (M : ℝ) : ℝ :=
  M * (2 ^ d * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d)

/-- `⟨σ_x Φ_n(f)⟩ ≤ C χ_n / N`, uniformly in `x`. -/
lemma critE_spin_fld_le (hd : 2 < d) {A : ℕ} (hA : 1 ≤ A) {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, f y ≤ M) (x : Site d) :
    critE d (spinCM x * fld A n f) ≤
      spinFldConst d A M * (boxSum (critG d) n / fieldNorm d n) := by
  have hN : 0 < fieldNorm d n := fieldNorm_pos (by omega) (by omega)
  have hG := critG_nonneg (d := d) (by omega)
  have h1 : critE d (spinCM x * fld A n f) =
      ∑ z ∈ symBox d (A * n), f (scalePt n z) / fieldNorm d n * critG d (x - z) := by
    simp only [fld, mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, critE_pair hd]
  have h2 : ∑ z ∈ symBox d (A * n), critG d (x - z) ≤
      2 ^ d * (((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * boxSum (critG d) n) := by
    have e : ∑ z ∈ symBox d (A * n), critG d (x - z) =
        ∑ z ∈ symBox d (A * n), critG d (-x + z) :=
      sum_congr rfl fun z _ => by
        rw [← criticalTwoPoint_even hd]; congr 1; abel
    rw [e]
    refine (critical_block_sum_le hd (by nlinarith : 1 ≤ A * n) (-x)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show 2 * (A * n) = 2 * A * n by ring]
    exact boxSum_mul_le hG (criticalTwoPoint_even hd) (criticalTwoPoint_isPosDefKernel hd) hn _
  rw [h1]
  calc ∑ z ∈ symBox d (A * n), f (scalePt n z) / fieldNorm d n * critG d (x - z)
      ≤ ∑ z ∈ symBox d (A * n), M / fieldNorm d n * critG d (x - z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hM _) hN.le) (hG _)
    _ = M / fieldNorm d n * ∑ z ∈ symBox d (A * n), critG d (x - z) := (mul_sum _ _ _).symm
    _ ≤ M / fieldNorm d n * (2 ^ d * (((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * boxSum (critG d) n)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by unfold spinFldConst; ring

omit [DecidableEq ι] in
/-- Every product of fields has a moment bounded uniformly in `n`. -/
lemma exists_prod_fld_bound (hd : 2 < d) (A : ℕ) (M : ℝ) (S : Finset ι) :
    ∃ K, 0 ≤ K ∧ ∀ n, 2 ≤ n → ∀ f : ι → (Fin d → ℝ) → ℝ, (∀ c y, |f c y| ≤ M) →
      ∫ ω, |∏ c ∈ S, fld A n (f c) ω| ∂(critFree d) ≤ K := by
  refine ⟨1 + ∑ _c : Fin S.card, |fieldMomentBound d A S.card M|, by positivity,
    fun n hn f hf => ?_⟩
  let e := S.equivFin
  have hprod : ∀ ω, |∏ c ∈ S, fld A n (f c) ω| =
      ∏ i : Fin S.card, |latticeField d A n (f (e.symm i)) ω| := fun ω => by
    rw [abs_prod, ← prod_coe_sort S, ← e.symm.prod_comp]
    exact prod_congr rfl fun i _ => by rw [fld_apply]
  have hint : ∀ i : Fin S.card, Integrable
      (fun ω => |latticeField d A n (f (e.symm i)) ω| ^ S.card) (critFree d) := fun i =>
    integrable_of_continuous ((continuous_latticeField _ _ _).abs.pow _)
  have hint0 : Integrable (fun ω => ∏ i : Fin S.card, |latticeField d A n (f (e.symm i)) ω|)
      (critFree d) := integrable_of_continuous
    (continuous_finsetProd _ fun i _ => (continuous_latticeField _ _ _).abs)
  simp_rw [hprod]
  calc ∫ ω, ∏ i : Fin S.card, |latticeField d A n (f (e.symm i)) ω| ∂(critFree d)
      ≤ ∫ ω, (1 + ∑ i : Fin S.card, |latticeField d A n (f (e.symm i)) ω| ^ S.card)
          ∂(critFree d) :=
        integral_mono hint0 ((integrable_const _).add (integrable_finsetSum _ fun i _ => hint i))
          fun ω => prod_le_one_add_sum_pow _ fun _ => abs_nonneg _
    _ = 1 + ∑ i : Fin S.card, ∫ ω, |latticeField d A n (f (e.symm i)) ω| ^ S.card
          ∂(critFree d) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hint i),
          integral_finsetSum _ fun i _ => hint i]
        simp
    _ ≤ _ := by
        gcongr with i
        exact (latticeField_pow_moment_le hd A hn (hf _)
          (card_pos.mpr ⟨_, (e.symm i).2⟩)).trans (le_abs_self _)

omit [DecidableEq ι] in
lemma abs_critE_prod_le {A n : ℕ} {S : Finset ι} {f : ι → (Fin d → ℝ) → ℝ} {K : ℝ}
    (h : ∫ ω, |∏ c ∈ S, fld A n (f c) ω| ∂(critFree d) ≤ K) :
    |critE d (∏ c ∈ S, fld A n (f c))| ≤ K := by
  refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) h)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ContinuousMap.prod_apply]

omit [DecidableEq ι] in
/-- **The error of factorization**, uniformly in the two sites: `O(χ_n / n^d)`. -/
theorem exists_pair_error_le (hd : 2 < d) {A : ℕ} (hA : 1 ≤ A) {M : ℝ} (hM0 : 0 ≤ M)
    (S : Finset ι) :
    ∃ K, 0 ≤ K ∧ ∀ n, 2 ≤ n → ∀ f : ι → (Fin d → ℝ) → ℝ, (∀ c y, 0 ≤ f c y) →
      (∀ c y, f c y ≤ M) → ∀ x y : Site d,
      critE d (spinCM x * spinCM y * ∏ c ∈ S, fld A n (f c)) -
        critE d (spinCM x * spinCM y) * critE d (∏ c ∈ S, fld A n (f c)) ≤
          K * (boxSum (critG d) n / (n : ℝ) ^ d) := by
  classical
  choose K0 hK00 hK0 using fun T : Finset ι => exists_prod_fld_bound (d := d) hd A M T
  set C := spinFldConst d A M
  have hC : 0 ≤ C := by unfold C spinFldConst; positivity
  refine ⟨∑ a ∈ S, ∑ b ∈ S.erase a, C ^ 2 * K0 ((S.erase a).erase b),
    sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (by positivity) (hK00 _),
    fun n hn f hf hfM x y => ?_⟩
  have hN : 0 < fieldNorm d n := fieldNorm_pos (by omega) (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hχ : 0 < boxSum (critG d) n := critical_boxSum_pos (by omega) n
  have hcone : ∀ c ∈ S, fld A n (f c) ∈ spinCone d := fun c _ => fld_mem (hf c)
  have habs : ∀ c y, |f c y| ≤ M := fun c y => by rw [abs_of_nonneg (hf c y)]; exact hfM c y
  have hr : (boxSum (critG d) n / fieldNorm d n) ^ 2 = boxSum (critG d) n / (n : ℝ) ^ d := by
    rw [div_pow, pow_fieldNorm_sq]; field_simp
  rw [sub_le_iff_le_add']
  refine (critE_pair_le S x y hcone).trans (add_le_add le_rfl ?_)
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun b hb => ?_
  have h1 := critE_spin_fld_le hd hA hn hM0 (hfM a) x
  have h2 := critE_spin_fld_le hd hA hn hM0 (hfM b) y
  have h3 := (le_abs_self _).trans (abs_critE_prod_le (hK0 ((S.erase a).erase b) n hn f habs))
  have h30 : 0 ≤ critE d (∏ c ∈ (S.erase a).erase b, fld A n (f c)) :=
    critE_prod_nonneg_finset _ fun c _ => fld_mem (hf c)
  have h20 : 0 ≤ critE d (spinCM y * fld A n (f b)) := by
    have := critE_prod_nonneg_finset (ψ := ![spinCM y, fld A n (f b)]) (univ : Finset (Fin 2))
      fun c _ => by
        fin_cases c
        · exact spinCM_mem y
        · exact fld_mem (hf b)
    simpa using this
  set r := boxSum (critG d) n / fieldNorm d n
  have hr0 : 0 ≤ r := by positivity
  calc _ ≤ (C * r) * ((C * r) * K0 ((S.erase a).erase b)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 h30 (by positivity)) (mul_nonneg h20 h30) (by positivity)
    _ = C ^ 2 * K0 ((S.erase a).erase b) * r ^ 2 := by ring
    _ = _ := by rw [hr]

/-! ## Pairing the correlations with tests of the configuration -/

section Pairing

variable [Fintype ι]

/-- `N^{-k} ∑_X F(X/n) ⟨∏ σ_{X_c}⟩`, the `k`-point function at scale `n` paired with `F`. -/
noncomputable def confSum (n : ℕ) (F : (ι → Fin d → ℝ) → ℝ) : ℝ :=
  ∑' X : ι → Site d, F (fun c => scalePt n (X c)) *
    (critE d (∏ c, spinCM (X c)) / fieldNorm d n ^ Fintype.card ι)

lemma mem_box_of_ne_zero {n A : ℕ} (hn : 1 ≤ n) {x : Site d}
    (h : ∀ i, |scalePt n x i| ≤ A) : x ∈ symBox d (A * n) := by
  rw [mem_symBox]
  intro i
  have h1 := h i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [scalePt, abs_div, Nat.abs_cast] at h1
  rw [div_le_iff₀ hnpos] at h1
  exact_mod_cast h1

/-- `F` vanishes unless every point lies in `[-A, A]^d`. -/
def ConfSupp (A : ℕ) (F : (ι → Fin d → ℝ) → ℝ) : Prop :=
  ∀ z, F z ≠ 0 → ∀ c i, |z c i| ≤ A

lemma confSum_eq_sum {n A : ℕ} (hn : 1 ≤ n) {F : (ι → Fin d → ℝ) → ℝ} (hF : ConfSupp A F) :
    confSum n F = ∑ X ∈ Fintype.piFinset fun _ : ι => symBox d (A * n),
      F (fun c => scalePt n (X c)) *
        (critE d (∏ c, spinCM (X c)) / fieldNorm d n ^ Fintype.card ι) := by
  refine tsum_eq_sum fun X hX => ?_
  by_contra h
  exact hX (Fintype.mem_piFinset.mpr fun c =>
    mem_box_of_ne_zero hn (hF _ (left_ne_zero_of_mul h) c))

/-- Sums over configurations of a function of two slots times a product. -/
lemma sum_pi_pair {V R : Type*} [CommRing R] (B : Finset V) (w : ι → V → R)
    (g : V → V → R) {i j : ι} (hij : i ≠ j) :
    ∑ X ∈ Fintype.piFinset fun _ : ι => B, g (X i) (X j) * ∏ c, w c (X c) =
      ∑ x ∈ B, ∑ y ∈ B, g x y * (w i x * w j y *
        ∏ c ∈ (univ.erase i).erase j, ∑ z ∈ B, w c z) := by
  classical
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have key : ∀ x ∈ B, ∀ y ∈ B, w i x * w j y * ∏ c ∈ (univ.erase i).erase j, ∑ z ∈ B, w c z =
      ∑ X ∈ Fintype.piFinset fun _ : ι => B, if X i = x ∧ X j = y then ∏ c, w c (X c) else 0 := by
    intro x hx y hy
    let w' : ι → V → R := fun c z =>
      if c = i then (if z = x then w i z else 0) else if c = j then (if z = y then w j z else 0)
        else w c z
    have h1 : ∏ c, ∑ z ∈ B, w' c z =
        w i x * w j y * ∏ c ∈ (univ.erase i).erase j, ∑ z ∈ B, w c z := by
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _ hj, ← mul_assoc]
      congr 1
      · simp [w', hij.symm, hx, hy]
      · refine prod_congr rfl fun c hc => sum_congr rfl fun z _ => ?_
        simp [w', ne_of_mem_erase hc, ne_of_mem_erase (mem_of_mem_erase hc)]
    rw [← h1, prod_univ_sum]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with h
    · refine prod_congr rfl fun c _ => ?_
      by_cases hci : c = i
      · subst hci; simp [w', h.1]
      · by_cases hcj : c = j
        · subst hcj; simp [w', h.2, hci]
        · simp [w', hci, hcj]
    · rw [not_and_or] at h
      rcases h with h | h
      · exact prod_eq_zero (mem_univ i) (by simp [w', h])
      · exact prod_eq_zero (mem_univ j) (by simp [w', h, hij.symm])
  have h2 : ∀ x ∈ B, ∀ y ∈ B, g x y * (w i x * w j y *
      ∏ c ∈ (univ.erase i).erase j, ∑ z ∈ B, w c z) =
      ∑ X ∈ Fintype.piFinset fun _ : ι => B,
        if X i = x ∧ X j = y then g (X i) (X j) * ∏ c, w c (X c) else 0 := fun x hx y hy => by
    rw [key x hx y hy, mul_sum]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with h
    · rw [h.1, h.2]
    · rw [mul_zero]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h2 x hx y hy]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun X hX => ?_
  have hX' := Fintype.mem_piFinset.mp hX
  simp [ite_and, hX' i, hX' j]

omit [DecidableEq ι] in
lemma smul_prod_eq (n : ℕ) (f : ι → (Fin d → ℝ) → ℝ) (X : ι → Site d) :
    ∏ c, ((f c (scalePt n (X c)) / fieldNorm d n) • (spinCM (X c) : SpinAlg d)) =
      ((∏ c, f c (scalePt n (X c))) / fieldNorm d n ^ Fintype.card ι) • ∏ c, spinCM (X c) := by
  rw [prod_smul, prod_div_distrib, prod_const, card_univ]

/-- The sum over a box of a product test is the smeared moment. -/
lemma sum_box_prod {n A : ℕ} (f : ι → (Fin d → ℝ) → ℝ) :
    ∑ X ∈ Fintype.piFinset fun _ : ι => symBox d (A * n), (∏ c, f c (scalePt n (X c))) *
      (critE d (∏ c, spinCM (X c)) / fieldNorm d n ^ Fintype.card ι) =
        critE d (∏ c, fld A n (f c)) := by
  simp only [fld]
  rw [prod_univ_sum, map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [smul_prod_eq, map_smul, smul_eq_mul]; ring

omit [DecidableEq ι] in
/-- For a product test, `confSum` is the smeared moment. -/
theorem confSum_prod {n A : ℕ} (hn : 1 ≤ n) {f : ι → (Fin d → ℝ) → ℝ}
    (hf : ∀ c, SupportedIn (A : ℝ) (f c)) :
    confSum n (fun z => ∏ c, f c (z c)) = critE d (∏ c, fld A n (f c)) := by
  classical
  rw [confSum_eq_sum (A := A) hn fun z hz c => hf c _ (prod_ne_zero_iff.mp hz c (mem_univ c))]
  exact sum_box_prod f

/-- For a function of two slots times a product test, `confSum` is a double sum. -/
theorem confSum_pair {n A : ℕ} (hn : 1 ≤ n) {f : ι → (Fin d → ℝ) → ℝ}
    (hf : ∀ c, SupportedIn (A : ℝ) (f c)) (g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) {i j : ι}
    (hij : i ≠ j) :
    confSum n (fun z => g (z i) (z j) * ∏ c, f c (z c)) =
      ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n),
        g (scalePt n x) (scalePt n y) * (f i (scalePt n x) / fieldNorm d n) *
          (f j (scalePt n y) / fieldNorm d n) *
          critE d (spinCM x * spinCM y * ∏ c ∈ (univ.erase i).erase j, fld A n (f c)) := by
  rw [confSum_eq_sum (A := A) hn fun z hz c =>
    hf c _ (prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) c (mem_univ c))]
  have h := sum_pi_pair (symBox d (A * n))
    (fun c z => (f c (scalePt n z) / fieldNorm d n) • (spinCM z : SpinAlg d))
    (fun x y => algebraMap ℝ (SpinAlg d) (g (scalePt n x) (scalePt n y))) hij
  have h' := congrArg (critE d) h
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_prod_eq] at h'
  rw [← sum_congr rfl fun X _ => ?_, h']
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    simp only [fld]; ring
  · ring

/-- Two points of the box at scaled distance at most `η`. -/
lemma card_near_le {n : ℕ} (hn : 1 ≤ n) (B : Finset (Site d)) {η : ℝ} (hη : 0 ≤ η) (x : Site d) :
    ((B.filter fun y => ∀ i, |scalePt n x i - scalePt n y i| ≤ η).card : ℝ) ≤
      (2 * (n * η) + 1) ^ d := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set m := ⌊(n : ℝ) * η⌋₊
  have hsub : (B.filter fun y => ∀ i, |scalePt n x i - scalePt n y i| ≤ η) ⊆
      (symBox d m).image fun z => x + z := by
    intro y hy
    refine mem_image.mpr ⟨y - x, mem_symBox.mpr fun i => ?_, by abel⟩
    have h := (mem_filter.mp hy).2 i
    simp only [scalePt] at h
    rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hnpos] at h
    have h2 : ((|y i - x i| : ℤ) : ℝ) ≤ n * η := by
      push_cast; rw [abs_sub_comm]; linarith
    have h3 : (|y i - x i|).toNat ≤ m := Nat.le_floor (by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _)]; exact h2)
    have := Int.toNat_of_nonneg (abs_nonneg (y i - x i))
    simp only [Pi.sub_apply]; omega
  calc ((B.filter fun y => ∀ i, |scalePt n x i - scalePt n y i| ≤ η).card : ℝ)
      ≤ ((symBox d m).card : ℝ) := by exact_mod_cast (card_le_card hsub).trans card_image_le
    _ = (2 * (m : ℝ) + 1) ^ d := by rw [card_symBox]; push_cast; ring
    _ ≤ _ := by gcongr; exact Nat.floor_le (by positivity)

/-- **The moments factorize near coinciding points.** -/
theorem exists_contact_bound (hd : 2 < d) {A : ℕ} (hA : 1 ≤ A) {M : ℝ} (hM0 : 0 ≤ M) {i j : ι}
    (hij : i ≠ j) :
    ∃ K, 0 ≤ K ∧ ∀ n, 2 ≤ n → ∀ f : ι → (Fin d → ℝ) → ℝ, (∀ c y, 0 ≤ f c y) →
      (∀ c y, f c y ≤ M) → (∀ c, SupportedIn (A : ℝ) (f c)) →
      ∀ (g : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (η : ℝ), 0 ≤ η → (∀ u v, 0 ≤ g u v) →
      (∀ u v, g u v ≤ 1) → (∀ u v, g u v ≠ 0 → ∀ l, |u l - v l| ≤ η) →
      |confSum n (fun z => g (z i) (z j) * ∏ c, f c (z c)) -
        confSum n (fun z : Fin 2 → Fin d → ℝ => g (z 0) (z 1) * ∏ c, ![f i, f j] c (z c)) *
          critE d (∏ c ∈ (univ.erase i).erase j, fld A n (f c))| ≤
        K * (2 * η + 1 / n) ^ d := by
  obtain ⟨K, hK0, hK⟩ := exists_pair_error_le (ι := ι) hd hA hM0 ((univ.erase i).erase j)
  refine ⟨M ^ 2 * K * (2 * A + 1) ^ d, by positivity,
    fun n hn f hf hfM hsupp g η hη hg0 hg1 hgη => ?_⟩
  set S := (univ.erase i).erase j
  set N := fieldNorm d n
  have hN : 0 < N := fieldNorm_pos (by omega) (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hχ : 0 < boxSum (critG d) n := critical_boxSum_pos (by omega) n
  set P := critE d (∏ c ∈ S, fld A n (f c))
  have h2 := confSum_pair (d := d) (ι := Fin 2) (n := n) (A := A) (by omega) (f := ![f i, f j])
    (fun c => by fin_cases c; exacts [hsupp i, hsupp j]) g (i := 0) (j := 1) (by decide)
  have hS2 : ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [hS2] at h2
  simp only [prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [h2, confSum_pair (by omega) hsupp g hij, sum_mul, ← sum_sub_distrib]
  simp only [sum_mul, ← sum_sub_distrib]
  set t : Site d → Site d → ℝ := fun x y =>
    g (scalePt n x) (scalePt n y) * (f i (scalePt n x) / N) * (f j (scalePt n y) / N) with ht
  set D : Site d → Site d → ℝ := fun x y => critE d (spinCM x * spinCM y * ∏ c ∈ S, fld A n (f c)) -
    critE d (spinCM x * spinCM y) * P
  have hD0 : ∀ x y, 0 ≤ D x y := fun x y => sub_nonneg.mpr
    (critE_pair_ge S x y fun c _ => fld_mem (hf c))
  have hDle : ∀ x y, D x y ≤ K * (boxSum (critG d) n / (n : ℝ) ^ d) := fun x y =>
    hK n hn f hf hfM x y
  have ht0 : ∀ x y, 0 ≤ t x y := fun x y => mul_nonneg (mul_nonneg (hg0 _ _)
    (div_nonneg (hf _ _) hN.le)) (div_nonneg (hf _ _) hN.le)
  set R := M ^ 2 / N ^ 2 * (K * (boxSum (critG d) n / (n : ℝ) ^ d))
  have hR0 : 0 ≤ R := by positivity
  have hterm : ∀ x y, t x y * D x y ≤
      if ∀ l, |scalePt n x l - scalePt n y l| ≤ η then R else 0 := by
    intro x y
    split_ifs with h
    · refine mul_le_mul ?_ (hDle x y) (hD0 x y) (by positivity)
      calc t x y ≤ 1 * (M / N) * (M / N) := by
            refine mul_le_mul (mul_le_mul (hg1 _ _) (div_le_div_of_nonneg_right (hfM _ _) hN.le)
              (div_nonneg (hf _ _) hN.le) zero_le_one)
              (div_le_div_of_nonneg_right (hfM _ _) hN.le) (div_nonneg (hf _ _) hN.le)
              (by positivity)
        _ = M ^ 2 / N ^ 2 := by ring
    · have : g (scalePt n x) (scalePt n y) = 0 := by
        by_contra hne; exact h (hgη _ _ hne)
      simp [ht, this]
  have heq : ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n),
      (t x y * critE d (spinCM x * spinCM y * ∏ c ∈ S, fld A n (f c)) -
        t x y * critE d (spinCM x * spinCM y) * P) =
      ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n), t x y * D x y :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [D]; ring
  rw [heq, abs_of_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (ht0 x y) (hD0 x y))]
  have hNsq : N ^ 2 = (n : ℝ) ^ d * boxSum (critG d) n := pow_fieldNorm_sq n
  calc ∑ x ∈ symBox d (A * n), ∑ y ∈ symBox d (A * n), t x y * D x y
      ≤ ∑ x ∈ symBox d (A * n), (2 * (n * η) + 1) ^ d * R := by
        refine sum_le_sum fun x _ => (sum_le_sum fun y _ => hterm x y).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_near_le (by omega) _ hη x) hR0
    _ = (2 * (A * n) + 1) ^ d * ((2 * (n * η) + 1) ^ d * R) := by
        rw [sum_const, card_symBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((2 * A + 1) * n) ^ d * ((2 * (n * η) + 1) ^ d * R) := by
        gcongr; nlinarith
    _ = M ^ 2 * K * (2 * A + 1) ^ d * (2 * η + 1 / n) ^ d := by
        have e : (2 * ((n : ℝ) * η) + 1) = n * (2 * η + 1 / n) := by field_simp
        rw [e, mul_pow, mul_pow]
        simp only [R, hNsq]
        have : (n : ℝ) ^ d ≠ 0 := by positivity
        field_simp

end Pairing

end StatMech.Ising.Scaling.Contact
