/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferLattice

/-!
# Symmetries of the Critical Ising Field Pass to Continuum Limits

Rung T3 of the continuum transfer in Z. Qiu's Proposition `prop:transfer` (arXiv:2612.26587,
`transfer.tex`): every subsequential limit of the mixed moments of the rescaled critical field
`Φ_n(f) = (n^d χ_n)^{-1/2} ∑_x f(x/n) σ_x` (`latticeField`, rung T1) is invariant under the
hyperoctahedral group of signed coordinate permutations and under all real translations.

A moment limit is recorded as in rung T2 (`IsMomentLimit`): along `φ`, for every `k`, every box
radius `A i` per test and every continuous test family `f`,
`∫ ∏ i, Φ_{φ m}^{A i}(f i) ∂(critFree d) → M k A f`.

Main results (`d ≥ 3`, `β = β_c`, `h = 0`):
* `latticeMoment_signedPerm`: exact lattice identity for every signed permutation
  `g z = (s_i z_{σ i})_i` (`s_i = ±1`) and every `n`: `⟨∏ Φ_n(f_i ∘ g)⟩ = ⟨∏ Φ_n(f_i)⟩`.
  The measure invariance of `ω ↦ ω ∘ g` is generated from the coordinate and diagonal site
  reflections of `LatticeReflection` (`mpSite_signedPerm`).
* `latticeMoment_translate`: exact lattice identity for every integer shift, once the tests and
  the shifted tests vanish outside the boxes.
* `latticeMoment_sub_le`: sup-norm Lipschitz bound for mixed moments, uniform in `n ≥ 2`:
  `|⟨∏ Φ_n(f_i)⟩ - ⟨∏ Φ_n(g_i)⟩| ≤ K ε` whenever `|f_i|, |g_i| ≤ M` and `|f_i - g_i| ≤ ε`.
* `IsMomentLimit.signedPerm_invariant`, `IsMomentLimit.translate_invariant`: the limit moments
  are invariant under the cubic group and under every real translation `y`
  (tests supported in `[-B, B]^d`, `|y_j| ≤ C`, box radii `A i ≥ B + C + 1`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Moment limits -/

/-- `M` is the limit of the mixed moments of the critical field along `φ`, for every continuous
test family and every choice of box radii `A i ≥ 1` (the shape produced by rung T2). -/
def IsMomentLimit (d : ℕ) (φ : ℕ → ℕ)
    (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ) (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ), (∀ i, Continuous (f i)) →
    (∀ i, 1 ≤ A i) → Tendsto (fun m => ∫ ω, ∏ i, latticeField d (A i) (φ m) (f i) ω ∂(critFree d)) atTop
      (𝓝 (M k A f))

/-! ## Integrability -/

lemma integrable_of_continuous {F : ConfigSpace (Site d) → ℝ} (hF : Continuous F) :
    Integrable F (critFree d) :=
  (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩).integrable _

lemma continuous_prod_latticeField {k n : ℕ} (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) :
    Continuous (fun ω => ∏ i, latticeField d (A i) n (f i) ω) :=
  continuous_finsetProd _ fun _ _ => continuous_latticeField _ _ _

/-! ## Site maps that preserve the critical state -/

/-- The configuration pulled back along a site map: `(pull T ω) x = ω (T x)`. -/
def pull (T : Site d → Site d) (ω : ConfigSpace (Site d)) : ConfigSpace (Site d) :=
  fun x => ω (T x)

/-- `ω ↦ ω ∘ T` preserves the critical free state. -/
def MPSite (d : ℕ) (T : Site d → Site d) : Prop :=
  MeasurePreserving (pull T) (critFree d) (critFree d)

lemma mpSite_id : MPSite d id := by
  have : pull (id : Site d → Site d) = id := rfl
  unfold MPSite; rw [this]; exact MeasurePreserving.id _

lemma MPSite.comp {T₁ T₂ : Site d → Site d} (h₁ : MPSite d T₁) (h₂ : MPSite d T₂) :
    MPSite d (T₁ ∘ T₂) := by
  have : pull (T₁ ∘ T₂) = pull T₂ ∘ pull T₁ := rfl
  unfold MPSite; rw [this]; exact MeasurePreserving.comp h₂ h₁

lemma mpSite_refl (R : SiteReflection d) : MPSite d R.θ :=
  R.measurePreserving_act (Ising.betaC d) 0

lemma mpSite_add (hd : 2 < d) (a : Site d) : MPSite d (fun x => x + a) := by
  have h := measurePreserving_shift_at_betaC hd (Multiplicative.ofAdd (-a))
  unfold MPSite
  convert h using 1
  funext ω x
  simp only [pull, shift_apply, ofAdd_inv_smul, sub_neg_eq_add]

/-- Coordinate permutation `x ↦ x ∘ σ` of sites. -/
def permSite (σ : Equiv.Perm (Fin d)) (x : Site d) : Site d := fun i => x (σ i)

/-- Sign flips of the coordinates in `N`. -/
def signSite (N : Finset (Fin d)) (x : Site d) : Site d := fun i => if i ∈ N then - x i else x i

/-- The signed permutation `x ↦ (s_i x_{σ i})_i` of sites, `s_i = ±1`. -/
def signedPerm (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Site d) : Site d :=
  fun i => (s i : ℤ) * x (σ i)

/-- The same signed permutation acting on `ℝ^d`. -/
noncomputable def signedPermR (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (z : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => ((s i : ℤ) : ℝ) * z (σ i)

lemma mpSite_permSite (σ : Equiv.Perm (Fin d)) : MPSite d (permSite σ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have : permSite (1 : Equiv.Perm (Fin d)) = id := rfl
    rw [this]; exact mpSite_id
  | swap_mul f x y hxy ih =>
    have : permSite (Equiv.swap x y * f) = permSite f ∘ (LatticeReflection.diagRefl hxy).θ := by
      funext z i; rfl
    rw [this]; exact ih.comp (mpSite_refl _)

lemma mpSite_signSite (N : Finset (Fin d)) : MPSite d (signSite N) := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    have : signSite (∅ : Finset (Fin d)) = id := by funext x i; simp [signSite]
    rw [this]; exact mpSite_id
  | insert j N hj ih =>
    have : signSite (insert j N) = (LatticeReflection.coordRefl j).θ ∘ signSite N := by
      funext x i
      by_cases h : i = j
      · subst h; simp [signSite, LatticeReflection.coordRefl, hj]
      · simp [signSite, LatticeReflection.coordRefl, Function.update, h]
    rw [this]; exact (mpSite_refl _).comp ih

lemma units_int_eq (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

lemma signedPerm_eq (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    signedPerm σ s = signSite (univ.filter fun i => (s i : ℤ) = -1) ∘ permSite σ := by
  funext x i
  simp only [signedPerm, signSite, permSite, Function.comp_apply, mem_filter, mem_univ,
    true_and]
  rcases units_int_eq (s i) with h | h <;> simp [h]

/-- **The cubic group preserves the critical state**: every signed permutation of sites. -/
theorem mpSite_signedPerm (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    MPSite d (signedPerm σ s) := by
  rw [signedPerm_eq]; exact (mpSite_signSite _).comp (mpSite_permSite σ)

lemma units_int_mul_self (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rcases units_int_eq u with h | h <;> simp [h]

/-- The inverse signed permutation. -/
lemma signedPerm_inv_left (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Site d) :
    signedPerm σ⁻¹ (fun i => s (σ⁻¹ i)) (signedPerm σ s x) = x := by
  funext i
  simp [signedPerm, ← mul_assoc]

lemma signedPerm_inv_right (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Site d) :
    signedPerm σ s (signedPerm σ⁻¹ (fun i => s (σ⁻¹ i)) x) = x := by
  funext i
  simp [signedPerm, ← mul_assoc]

lemma signedPerm_mem_symBox (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) {m : ℕ} {x : Site d}
    (hx : x ∈ symBox d m) : signedPerm σ s x ∈ symBox d m := by
  rw [mem_symBox] at hx ⊢
  intro i
  rcases units_int_eq (s i) with h | h <;> simp [signedPerm, h, hx (σ i)]

lemma scalePt_signedPerm (n : ℕ) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) (x : Site d) :
    scalePt n (signedPerm σ s x) = signedPermR σ s (scalePt n x) := by
  funext i; simp [scalePt, signedPerm, signedPermR, mul_div_assoc]

lemma spin_pull (T : Site d → Site d) (ω : ConfigSpace (Site d)) (x : Site d) :
    spin (pull T ω) x = spin ω (T x) := rfl

/-! ## Exact lattice identities -/

/-- `Φ_n(f ∘ g)(ω ∘ g) = Φ_n(f)(ω)` for a signed permutation `g`. -/
theorem latticeField_signedPerm (A n : ℕ) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (f : (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (f ∘ signedPermR σ s) (pull (signedPerm σ s) ω) =
      latticeField d A n f ω := by
  unfold latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine sum_nbij' (signedPerm σ s) (signedPerm σ⁻¹ (fun i => s (σ⁻¹ i)))
    (fun x hx => signedPerm_mem_symBox _ _ hx) (fun x hx => signedPerm_mem_symBox _ _ hx)
    (fun x _ => signedPerm_inv_left σ s x) (fun x _ => signedPerm_inv_right σ s x)
    (fun x _ => ?_)
  rw [spin_pull, Function.comp_apply, scalePt_signedPerm]

/-- **Cubic invariance of the lattice moments**, every `n`, no support hypothesis. -/
theorem latticeMoment_signedPerm (n : ℕ) {k : ℕ} (A : Fin k → ℕ)
    (f : Fin k → (Fin d → ℝ) → ℝ) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    ∫ ω, ∏ i, latticeField d (A i) n (f i ∘ signedPermR σ s) ω ∂(critFree d) =
      ∫ ω, ∏ i, latticeField d (A i) n (f i) ω ∂(critFree d) := by
  have h := mpSite_signedPerm (d := d) σ s
  calc ∫ ω, ∏ i, latticeField d (A i) n (f i ∘ signedPermR σ s) ω ∂(critFree d)
      = ∫ ω, ∏ i, latticeField d (A i) n (f i ∘ signedPermR σ s) ω
          ∂((critFree d).map (pull (signedPerm σ s))) := by rw [h.map_eq]
    _ = ∫ ω, ∏ i, latticeField d (A i) n (f i ∘ signedPermR σ s) (pull (signedPerm σ s) ω)
          ∂(critFree d) :=
        integral_map h.measurable.aemeasurable
          (continuous_prod_latticeField A _).aestronglyMeasurable
    _ = _ := by simp_rw [latticeField_signedPerm]

lemma mem_symBox_of_supportedIn {A n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : SupportedIn (A : ℝ) f) {x : Site d} (hx : f (scalePt n x) ≠ 0) :
    x ∈ symBox d (A * n) := by
  rw [mem_symBox]
  intro i
  have h1 := hf _ hx i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [scalePt, abs_div, Nat.abs_cast] at h1
  rw [div_le_iff₀ hnpos] at h1
  have : ((|x i| : ℤ) : ℝ) ≤ ((A * n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma scalePt_add (n : ℕ) (x a : Site d) :
    scalePt n (x + a) = scalePt n x + scalePt n a := by
  funext i; simp [scalePt, add_div]

lemma scalePt_sub (n : ℕ) (x a : Site d) :
    scalePt n (x - a) = scalePt n x - scalePt n a := by
  funext i; simp [scalePt, sub_div]

/-- `Φ_n(f(· - a/n))(ω) = Φ_n(f)(ω(· + a))` once both tests vanish outside `[-A, A]^d`. -/
theorem latticeField_translate {A n : ℕ} (hn : 1 ≤ n) (a : Site d) {f : (Fin d → ℝ) → ℝ}
    (hf : SupportedIn (A : ℝ) f) (hfa : SupportedIn (A : ℝ) (fun z => f (z - scalePt n a)))
    (ω : ConfigSpace (Site d)) :
    latticeField d A n (fun z => f (z - scalePt n a)) ω =
      latticeField d A n f (pull (fun x => x + a) ω) := by
  unfold latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine sum_bij_ne_zero (fun x _ _ => x - a) (fun x _ hx => ?_) (fun x₁ _ _ x₂ _ _ h => ?_)
    (fun z _ hz => ?_) (fun x _ _ => ?_)
  · refine mem_symBox_of_supportedIn hn hf ?_
    intro h0
    apply hx
    show f (scalePt n x - scalePt n a) * spin ω x = 0
    rw [← scalePt_sub, h0, zero_mul]
  · simpa using h
  · refine ⟨z + a, mem_symBox_of_supportedIn hn hfa ?_, ?_, by simp⟩
    · intro h0; apply hz
      simp only [scalePt_add, add_sub_cancel_right] at h0
      rw [h0, zero_mul]
    · simpa [scalePt_add, spin_pull] using hz
  · show f (scalePt n x - scalePt n a) * spin ω x = _
    rw [← scalePt_sub, spin_pull, sub_add_cancel]

/-- **Translation invariance of the lattice moments** for integer shifts. -/
theorem latticeMoment_translate (hd : 2 < d) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (A : Fin k → ℕ)
    (f : Fin k → (Fin d → ℝ) → ℝ) (a : Site d) (hf : ∀ i, SupportedIn (A i : ℝ) (f i))
    (hfa : ∀ i, SupportedIn (A i : ℝ) (fun z => f i (z - scalePt n a))) :
    ∫ ω, ∏ i, latticeField d (A i) n (fun z => f i (z - scalePt n a)) ω ∂(critFree d) =
      ∫ ω, ∏ i, latticeField d (A i) n (f i) ω ∂(critFree d) := by
  have h := mpSite_add hd a
  simp_rw [latticeField_translate hn a (hf _) (hfa _)]
  rw [← integral_map h.measurable.aemeasurable
    (continuous_prod_latticeField A f).aestronglyMeasurable, h.map_eq]

/-! ## A uniform sup-norm Lipschitz bound for mixed moments -/

/-- Telescoping bound `|∏ x - ∏ y| ≤ (∑ |x_i - y_i|) ∏ (1 + |x_i| + |y_i|)`. -/
lemma abs_prod_sub_prod_le {k : ℕ} (x y : Fin k → ℝ) :
    |∏ i, x i - ∏ i, y i| ≤ (∑ i, |x i - y i|) * ∏ i, (1 + |x i| + |y i|) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun i => x i.succ) (fun i => y i.succ)
    set P := ∏ i : Fin k, x i.succ
    set Q := ∏ i : Fin k, y i.succ
    set W := ∏ i : Fin k, (1 + |x i.succ| + |y i.succ|)
    set S := ∑ i : Fin k, |x i.succ - y i.succ|
    have hW : 0 ≤ W := prod_nonneg fun i _ => by positivity
    have hS : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
    have hP : |P| ≤ W := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
        linarith [abs_nonneg (y i.succ)]
    have h1 : |x 0 * P - y 0 * Q| ≤ |x 0 - y 0| * |P| + |y 0| * |P - Q| := by
      calc |x 0 * P - y 0 * Q| = |(x 0 - y 0) * P + y 0 * (P - Q)| := by ring_nf
        _ ≤ |(x 0 - y 0) * P| + |y 0 * (P - Q)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hD := abs_nonneg (x 0 - y 0)
    have hx0 := abs_nonneg (x 0)
    have hy0 := abs_nonneg (y 0)
    have h2 : |x 0 - y 0| * |P| + |y 0| * |P - Q| ≤ |x 0 - y 0| * W + |y 0| * (S * W) := by
      gcongr
    refine h1.trans (h2.trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hD hW) hx0, mul_nonneg (mul_nonneg hD hW) hy0,
      mul_nonneg hS hW, mul_nonneg (mul_nonneg hS hW) hx0]

/-- AM-GM in the crude form `∏_{i < k} w_i ≤ 1 + ∑ w_i^k`. -/
lemma prod_le_one_add_sum_pow {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∏ i, w i ≤ 1 + ∑ i, w i ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hgm := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun _ => (k : ℝ)⁻¹)
    (fun i => w i ^ k) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk'])
    (fun i _ => pow_nonneg (hw i) k)
  simp only [Real.pow_rpow_inv_natCast (hw _) hk.ne'] at hgm
  have hle : ∑ i, (k : ℝ)⁻¹ * w i ^ k ≤ ∑ i, w i ^ k := sum_le_sum fun i _ => by
    have : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    nlinarith [pow_nonneg (hw i) k]
  linarith

lemma one_add_add_pow_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + a + b) ^ m ≤ 3 ^ m * (1 + a ^ m + b ^ m) := by
  have ham := pow_nonneg ha m
  have hbm := pow_nonneg hb m
  set c := max (max 1 a) b with hc
  have h1 : 1 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : a ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : b ≤ c := le_max_right _ _
  have hcm : c ^ m ≤ 1 + a ^ m + b ^ m := by
    rcases max_choice (max 1 a) b with h | h <;> rw [hc, h]
    · rcases max_choice (1 : ℝ) a with h' | h' <;> rw [h']
      · rw [one_pow]; linarith
      · linarith
    · linarith
  calc (1 + a + b) ^ m ≤ (3 * c) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    _ = 3 ^ m * c ^ m := mul_pow _ _ _
    _ ≤ _ := by gcongr

/-- The constant of `latticeMoment_moment_le` (rung T1): `2 (√(8 (8A+2)^d (2A+1)^d p) M)^p`. -/
noncomputable def fieldMomentBound (d A : ℕ) (p M : ℝ) : ℝ :=
  2 * (Real.sqrt (8 * ((4 * (2 * A) + 2 : ℕ) : ℝ) ^ d * ((2 * A + 1 : ℕ) : ℝ) ^ d * p) * M) ^ p

lemma latticeField_pow_moment_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {m : ℕ} (hm : 0 < m) :
    ∫ ω, |latticeField d A n f ω| ^ m ∂(critFree d) ≤ fieldMomentBound d A m M := by
  have h := latticeField_moment_le hd A hn hM (p := (m : ℝ)) (by exact_mod_cast hm)
  have heq : ∀ ω, |latticeField d A n f ω| ^ m = |latticeField d A n f ω| ^ (m : ℝ) :=
    fun ω => (Real.rpow_natCast _ _).symm
  simp_rw [heq]
  exact h

lemma latticeField_sub_sq_le (hd : 2 < d) (A : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {f g : (Fin d → ℝ) → ℝ} {ε : ℝ} (h : ∀ y, |f y - g y| ≤ ε) :
    ∫ ω, (latticeField d A n f ω - latticeField d A n g ω) ^ 2 ∂(critFree d) ≤
      fieldMomentBound d A 2 1 * ε ^ 2 := by
  have h2 := latticeField_sub_moment_le hd A hn h (p := 2) two_pos
  have heq : ∀ ω, (latticeField d A n f ω - latticeField d A n g ω) ^ 2 =
      |latticeField d A n f ω - latticeField d A n g ω| ^ (2 : ℝ) := fun ω => by
    rw [Real.rpow_two, sq_abs]
  simp_rw [heq]
  refine h2.trans (le_of_eq ?_)
  unfold fieldMomentBound
  simp only [Real.rpow_two, mul_one, mul_pow]
  ring

/-- The Lipschitz constant of `latticeMoment_sub_le`. It does not depend on `n`. -/
noncomputable def momentLipConst (d k : ℕ) (A : Fin k → ℕ) (M : ℝ) : ℝ :=
  ∑ _j : Fin k, (fieldMomentBound d (A _j) 2 1 / 2 +
    (1 + ∑ i : Fin k, 3 ^ (2 * k) * (1 + 2 * fieldMomentBound d (A i) ((2 * k : ℕ) : ℝ) M)) / 2)

/-- **Uniform sup-norm Lipschitz bound for mixed moments.** For `d ≥ 3`, `n ≥ 2`,
`|f_i|, |g_i| ≤ M` and `|f_i - g_i| ≤ ε`,
`|⟨∏ Φ_n(f_i)⟩ - ⟨∏ Φ_n(g_i)⟩| ≤ K ε` with `K = momentLipConst d k A M` independent of `n`. -/
theorem latticeMoment_sub_le (hd : 2 < d) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (A : Fin k → ℕ)
    (f g : Fin k → (Fin d → ℝ) → ℝ) {M ε : ℝ} (hε : 0 < ε) (hf : ∀ i y, |f i y| ≤ M)
    (hg : ∀ i y, |g i y| ≤ M) (hfg : ∀ i y, |f i y - g i y| ≤ ε) :
    |∫ ω, ∏ i, latticeField d (A i) n (f i) ω ∂(critFree d) -
        ∫ ω, ∏ i, latticeField d (A i) n (g i) ω ∂(critFree d)| ≤
      momentLipConst d k A M * ε := by
  set μ := critFree d
  set X : Fin k → ConfigSpace (Site d) → ℝ := fun i => latticeField d (A i) n (f i) with hXdef
  set Y : Fin k → ConfigSpace (Site d) → ℝ := fun i => latticeField d (A i) n (g i) with hYdef
  have hXc : ∀ i, Continuous (X i) := fun i => continuous_latticeField _ _ _
  have hYc : ∀ i, Continuous (Y i) := fun i => continuous_latticeField _ _ _
  set Q : ConfigSpace (Site d) → ℝ := fun ω => ∏ i, (1 + |X i ω| + |Y i ω|) with hQdef
  have hQc : Continuous Q := continuous_finsetProd _ fun i _ =>
    (continuous_const.add (hXc i).abs).add (hYc i).abs
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => prod_nonneg fun i _ => by positivity
  -- pointwise bounds
  have hpt : ∀ ω, |∏ i, X i ω - ∏ i, Y i ω| ≤
      ∑ j, ((X j ω - Y j ω) ^ 2 / (2 * ε) + ε / 2 * Q ω ^ 2) := by
    intro ω
    refine (abs_prod_sub_prod_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have key : 2 * ε * (|X j ω - Y j ω| * Q ω) ≤ (X j ω - Y j ω) ^ 2 + ε ^ 2 * Q ω ^ 2 := by
      nlinarith [sq_nonneg (|X j ω - Y j ω| - ε * Q ω), sq_abs (X j ω - Y j ω)]
    have hre : (X j ω - Y j ω) ^ 2 / (2 * ε) + ε / 2 * Q ω ^ 2 =
        ((X j ω - Y j ω) ^ 2 + ε ^ 2 * Q ω ^ 2) / (2 * ε) := by
      field_simp
    rw [hre, le_div_iff₀ (by positivity)]
    linarith
  have hQ2 : ∀ ω, Q ω ^ 2 ≤
      1 + ∑ i, 3 ^ (2 * k) * (1 + |X i ω| ^ (2 * k) + |Y i ω| ^ (2 * k)) := by
    intro ω
    have h := prod_le_one_add_sum_pow (fun i => (1 + |X i ω| + |Y i ω|) ^ 2)
      (fun i => by positivity)
    have hQe : Q ω ^ 2 = ∏ i, (1 + |X i ω| + |Y i ω|) ^ 2 := (prod_pow _ _ _).symm
    rw [hQe]
    refine h.trans ?_
    gcongr with i
    rw [← pow_mul]
    exact one_add_add_pow_le _ (abs_nonneg _) (abs_nonneg _)
  -- integrated bounds
  have hint : ∀ {F : ConfigSpace (Site d) → ℝ}, Continuous F → Integrable F μ :=
    fun hF => integrable_of_continuous hF
  have hDc : ∀ j, Continuous fun ω => (X j ω - Y j ω) ^ 2 := fun j => ((hXc j).sub (hYc j)).pow 2
  have hpowc : ∀ (Z : ConfigSpace (Site d) → ℝ), Continuous Z →
      Continuous fun ω => |Z ω| ^ (2 * k) := fun Z hZ => hZ.abs.pow _
  have hXm : ∀ i, ∫ ω, |X i ω| ^ (2 * k) ∂μ ≤ fieldMomentBound d (A i) ((2 * k : ℕ) : ℝ) M :=
    fun i => latticeField_pow_moment_le hd (A i) hn (hf i) (by have := i.pos; omega)
  have hYm : ∀ i, ∫ ω, |Y i ω| ^ (2 * k) ∂μ ≤ fieldMomentBound d (A i) ((2 * k : ℕ) : ℝ) M :=
    fun i => latticeField_pow_moment_le hd (A i) hn (hg i) (by have := i.pos; omega)
  have hQint : ∫ ω, Q ω ^ 2 ∂μ ≤
      1 + ∑ i, 3 ^ (2 * k) * (1 + 2 * fieldMomentBound d (A i) ((2 * k : ℕ) : ℝ) M) := by
    have hRc : ∀ i, Continuous fun ω =>
        3 ^ (2 * k) * (1 + |X i ω| ^ (2 * k) + |Y i ω| ^ (2 * k)) := fun i =>
      continuous_const.mul ((continuous_const.add (hpowc _ (hXc i))).add (hpowc _ (hYc i)))
    calc ∫ ω, Q ω ^ 2 ∂μ
        ≤ ∫ ω, (1 + ∑ i, 3 ^ (2 * k) * (1 + |X i ω| ^ (2 * k) + |Y i ω| ^ (2 * k))) ∂μ :=
          integral_mono (hint (hQc.pow 2))
            (hint (continuous_const.add (continuous_finsetSum _ fun i _ => hRc i))) hQ2
      _ = 1 + ∑ i, 3 ^ (2 * k) *
            (1 + ∫ ω, |X i ω| ^ (2 * k) ∂μ + ∫ ω, |Y i ω| ^ (2 * k) ∂μ) := by
          rw [integral_add (integrable_const _)
            (hint (continuous_finsetSum _ fun i _ => hRc i)),
            integral_finsetSum _ (fun i _ => hint (hRc i))]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          congr 1
          rw [integral_add (f := fun ω => 1 + |X i ω| ^ (2 * k))
            (g := fun ω => |Y i ω| ^ (2 * k))
            (hint (continuous_const.add (hpowc _ (hXc i)))) (hint (hpowc _ (hYc i))),
            integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => |X i ω| ^ (2 * k))
            (integrable_const _) (hint (hpowc _ (hXc i)))]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ _ := by
          refine add_le_add le_rfl (sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith [hXm i, hYm i]
  -- assemble
  rw [← integral_sub (hint (continuous_prod_latticeField A f))
    (hint (continuous_prod_latticeField A g))]
  refine abs_integral_le_integral_abs.trans ?_
  have hsumc : Continuous fun ω => ∑ j, ((X j ω - Y j ω) ^ 2 / (2 * ε) + ε / 2 * Q ω ^ 2) :=
    continuous_finsetSum _ fun j _ => ((hDc j).div_const _).add (continuous_const.mul (hQc.pow 2))
  refine (integral_mono (hint ((continuous_prod_latticeField A f).sub
    (continuous_prod_latticeField A g)).abs) (hint hsumc) hpt).trans ?_
  rw [integral_finsetSum (f := fun j ω => (X j ω - Y j ω) ^ 2 / (2 * ε) + ε / 2 * Q ω ^ 2) _
    (fun j _ => hint (((hDc j).div_const _).add (continuous_const.mul (hQc.pow 2)))),
    momentLipConst, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [integral_add (f := fun ω => (X j ω - Y j ω) ^ 2 / (2 * ε))
    (g := fun ω => ε / 2 * Q ω ^ 2) (hint ((hDc j).div_const _))
    (hint (continuous_const.mul (hQc.pow 2))), integral_div, integral_const_mul]
  have hD := latticeField_sub_sq_le hd (A j) hn (hfg j)
  have h1 : (∫ ω, (X j ω - Y j ω) ^ 2 ∂μ) / (2 * ε) ≤ fieldMomentBound d (A j) 2 1 * ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ∫ ω, (X j ω - Y j ω) ^ 2 ∂μ ≤ fieldMomentBound d (A j) 2 1 * ε ^ 2 := hD
      _ = _ := by ring
  have h2 : ε / 2 * ∫ ω, Q ω ^ 2 ∂μ ≤ ε / 2 *
      (1 + ∑ i, 3 ^ (2 * k) * (1 + 2 * fieldMomentBound d (A i) ((2 * k : ℕ) : ℝ) M)) :=
    mul_le_mul_of_nonneg_left hQint (by positivity)
  nlinarith [h1, h2]

/-! ## Passage to the limit -/

/-- **Cubic invariance of every moment limit.** -/
theorem IsMomentLimit.signedPerm_invariant {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ) :
    M k A (fun i => f i ∘ signedPermR σ s) = M k A f := by
  have hg : Continuous (signedPermR σ s) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply _)
  have h1 := hM k A (fun i => f i ∘ signedPermR σ s) (fun i => (hf i).comp hg) hA
  have h0 := hM k A f hf hA
  have heq : (fun m => ∫ ω, ∏ i, latticeField d (A i) (φ m) (f i ∘ signedPermR σ s) ω
      ∂(critFree d)) = fun m => ∫ ω, ∏ i, latticeField d (A i) (φ m) (f i) ω ∂(critFree d) :=
    funext fun m => latticeMoment_signedPerm (φ m) A f σ s
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h0

lemma SupportedIn.mono {A B : ℝ} (h : A ≤ B) {f : (Fin d → ℝ) → ℝ} (hf : SupportedIn A f) :
    SupportedIn B f :=
  fun y hy i => (hf y hy i).trans h

lemma isCompact_cube (B : ℝ) : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma mem_cube_of_abs_le {B : ℝ} {z : Fin d → ℝ} (h : ∀ i, |z i| ≤ B) :
    z ∈ Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B :=
  fun i _ => abs_le.mp (h i)

/-- The rescaled floor `⌊n y⌋ ∈ ℤ^d`. -/
noncomputable def floorSite (n : ℕ) (y : Fin d → ℝ) : Site d := fun j => ⌊(n : ℝ) * y j⌋

lemma scalePt_floorSite_bounds {n : ℕ} (hn : 1 ≤ n) (y : Fin d → ℝ) (j : Fin d) :
    y j - 1 / n < scalePt n (floorSite n y) j ∧ scalePt n (floorSite n y) j ≤ y j := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [scalePt, floorSite]
  constructor
  · rw [lt_div_iff₀ hnpos, sub_mul, one_div, inv_mul_cancel₀ hnpos.ne']
    have := Int.lt_floor_add_one ((n : ℝ) * y j)
    linarith
  · rw [div_le_iff₀ hnpos]
    have := Int.floor_le ((n : ℝ) * y j)
    linarith

/-- **Translation invariance of every moment limit**, all real shifts `y`. The tests vanish
outside `[-B, B]^d` (`B ≥ 0`), `|y_j| ≤ C`, and the box radii satisfy `A i ≥ B + C + 1`. -/
theorem IsMomentLimit.translate_invariant (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (hf : ∀ i, Continuous (f i))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hsupp : ∀ i, SupportedIn B (f i)) (y : Fin d → ℝ)
    (hy : ∀ j, |y j| ≤ C) (hA : ∀ i, B + C + 1 ≤ A i) :
    M k A (fun i z => f i (z - y)) = M k A f := by
  set fy : Fin k → (Fin d → ℝ) → ℝ := fun i z => f i (z - y) with hfy_def
  have hfy : ∀ i, Continuous (fy i) := fun i => (hf i).comp (continuous_id.sub continuous_const)
  have hA1 : ∀ i, 1 ≤ A i := fun i => by
    have := hA i
    exact_mod_cast (by linarith : (1 : ℝ) ≤ A i)
  have h1 := hM k A fy hfy hA1
  have h0 := hM k A f hf hA1
  -- compact support, bounds, uniform continuity
  have hcs : ∀ i, HasCompactSupport (f i) := fun i =>
    HasCompactSupport.intro (isCompact_cube B) fun z hz => by
      by_contra hne
      exact hz (mem_cube_of_abs_le (hsupp i z hne))
  choose Cb hCb using fun i => (hf i).bounded_above_of_compact_support (hcs i)
  set Mb := ∑ i, |Cb i|
  have hMb : ∀ i z, |f i z| ≤ Mb := fun i z => by
    have h := hCb i z
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |Cb j|) (fun j _ => abs_nonneg _) (mem_univ i)))
  set F : (Fin d → ℝ) → (Fin k → ℝ) := fun z i => f i z
  have hFcs : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_cube B) fun z hz => by
      funext i
      by_contra hne
      exact hz (mem_cube_of_abs_le (hsupp i z hne))
  have hUC : UniformContinuous F :=
    hFcs.uniformContinuous_of_continuous (continuous_pi hf)
  set K := momentLipConst d k A Mb
  set mom : (Fin k → (Fin d → ℝ) → ℝ) → ℕ → ℝ :=
    fun g m => ∫ ω, ∏ i, latticeField d (A i) (φ m) (g i) ω ∂(critFree d)
  have key : ∀ η > 0, ∀ᶠ m in atTop, |mom fy m - mom f m| ≤ K * η := by
    intro η hη
    obtain ⟨δ, hδ, hδη⟩ := Metric.uniformContinuous_iff.mp hUC η hη
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [hφ.eventually_ge_atTop (max 2 N0)] with m hm
    have hN2 : 2 ≤ φ m := le_trans (le_max_left _ _) hm
    have hN1 : 1 ≤ φ m := by omega
    have hNpos : (0 : ℝ) < φ m := by exact_mod_cast hN1
    have hN0m : (N0 : ℝ) ≤ φ m := by exact_mod_cast le_trans (le_max_right _ _) hm
    have hinvδ : 1 / (φ m : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hδ).mp (hN0.trans_le hN0m)
      linarith
    have hinv1 : 1 / (φ m : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast hN1
    set a := floorSite (φ m) y
    set b := scalePt (φ m) a
    have hb := scalePt_floorSite_bounds hN1 y
    have hbabs : ∀ j, |b j| ≤ C + 1 := fun j => by
      obtain ⟨h1, h2⟩ := hb j
      have := abs_le.mp (hy j)
      rw [abs_le]; constructor <;> linarith
    have hsuppA : ∀ i, SupportedIn (A i : ℝ) (f i) := fun i =>
      (hsupp i).mono (by linarith [hA i])
    have hsuppS : ∀ i, SupportedIn (A i : ℝ) (fun z => f i (z - b)) := fun i z hz j => by
      have h := hsupp i _ hz j
      simp only [Pi.sub_apply] at h
      have := abs_sub_abs_le_abs_sub (z j) (b j)
      linarith [hbabs j, hA i]
    have hlat := latticeMoment_translate hd hN1 A f a hsuppA hsuppS
    change |mom fy m - ∫ ω, ∏ i, latticeField d (A i) (φ m) (f i) ω ∂(critFree d)| ≤ K * η
    rw [← hlat]
    refine latticeMoment_sub_le hd hN2 A fy (fun i z => f i (z - b)) hη (fun i z => hMb i _)
      (fun i z => hMb i _) (fun i z => ?_)
    have hdist : dist (z - y) (z - b) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_pi_lt_iff hδ]
      intro j
      obtain ⟨h1, h2⟩ := hb j
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h := hδη hdist
    have := dist_le_pi_dist (F (z - y)) (F (z - b)) i
    rw [Real.dist_eq] at this
    exact (this.trans h.le)
  have hlim : Tendsto (fun m => mom fy m - mom f m) atTop (𝓝 (M k A fy - M k A f)) := h1.sub h0
  have hbound : ∀ η > 0, |M k A fy - M k A f| ≤ K * η := fun η hη =>
    le_of_tendsto ((continuous_abs.tendsto _).comp hlim) (key η hη)
  have hK : Tendsto (fun η : ℝ => K * η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => K * η) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0' : |M k A fy - M k A f| ≤ 0 :=
    ge_of_tendsto hK (eventually_nhdsWithin_of_forall fun η hη => hbound η hη)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0')

end StatMech.Ising.Scaling.Transfer
