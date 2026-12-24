/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldSchwinger
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTemperedOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzJoint

/-!
# The Osterwalder–Schrader Properties on Joint Tests

`TemperedOSProperties` states Euclidean invariance, reflection positivity and clustering of a limit
field of the critical 3D Ising model for products of tests `f₁ ⊗ ⋯ ⊗ f_k`. `limitField_joint` proves
them for all joint tests, Schwartz functions `F` on `(ℝ³)^k`, as properties of the `k`-point
functions `S k` of `LimitFieldSchwinger` (`JointSchwingerProperties`):

* `growth`: `|S k F| ≤ α (k!)^26 |F|_{24 k}`, the linear growth condition (E0');
* `unique`: `S k` is the only continuous linear functional with `S k (f₁ ⊗ ⋯ ⊗ f_k) = 𝔼 ∏ T fᵢ`;
* `euclid`: `S k (F ∘ g) = S k F` for rotations, reflections and translations `g` (E1);
* `reflectionPositive`: `0 ≤ ∑_{m, n} S (m + n) (ΘF_m ⊗ F_n)` for all finite sequences of joint
  tests `F_n` supported in a half space, in every plane (E2);
* `symmetric`: `S k (F ∘ σ) = S k F` for permutations `σ` of the points (E3);
* `clustering`: `S (k + l) (F ⊗ G(· - b)) → S k F * S l G` as `|b| → ∞` (E4).

These are the conditions (E0')-(E4) of K. Osterwalder and R. Schrader, *Axioms for Euclidean Green's
functions II*, for real test functions. For complex tests `F_n = A_n + i B_n` the sum in (E2) is the
sum for `A` plus the sum for `B`: the mixed terms cancel by `reflectionSymmetric`, see
`JointSchwingerProperties.reflectionPositive_complex`. The planes are
not restricted to coordinate planes, and in (E4) `b` goes to infinity in any way.

The proof: combinations of products of tests are dense, also with supports in a half space
(`mem_closure_span_tensorS`), on them each statement is one about `𝔼 Y Z` for square integrable
functions `Y` and `Z` of finitely many `T fᵢ`, and `S (m + n) (F ⊗ G)` is continuous in `(F, G)`
(`continuous_appendS`). For clustering the approximation must be uniform in `b`; this is the
Cauchy–Schwarz inequality `sq_append_le` with the invariance under translations.

## What is not covered

* No reconstruction theorem (a quantum field in Minkowski space) is proved.
* Uniqueness of the limit field, scale invariance, conformal invariance, and that the law is not
  Gaussian are not proved.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology Finset SchwartzMap
open scoped InnerProductSpace ENNReal Matrix ComplexOrder ComplexConjugate
open StatMech.SchwartzKernel StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.AngularInduction

variable {d k l m n : ℕ}

/-! ## Motions of joint tests -/

/-- The motion `F ↦ F(Oᵀ(x₁ - b), …, Oᵀ(x_k - b))` of a joint test. -/
noncomputable def euclidK {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ) :
    𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin k → Fin d → ℝ, ℝ) :=
  (compSubConstCLM ℝ fun _ => b).comp
    (compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.piCongrRight fun _ => rotCLE hO))

lemma euclidK_apply {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ)
    (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (x : Fin k → Fin d → ℝ) :
    euclidK hO b F x = F fun i => Oᵀ *ᵥ (x i - b) := rfl

lemma euclidK_tensorS {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ)
    (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    euclidK hO b (tensorS f) = tensorS fun i => euclidS hO b (f i) := by
  ext x; rfl

lemma euclidK_appendS {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (b : Fin d → ℝ)
    (F : 𝓢(Fin m → Fin d → ℝ, ℝ)) (G : 𝓢(Fin n → Fin d → ℝ, ℝ)) :
    euclidK hO b (appendS F G) = appendS (euclidK hO b F) (euclidK hO b G) := by
  ext x; rfl

/-- The translation of all points of a joint test by `b`. -/
noncomputable def shiftK (b : Fin d → ℝ) : 𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin k → Fin d → ℝ, ℝ) :=
  compSubConstCLM ℝ fun _ => b

lemma shiftK_apply (b : Fin d → ℝ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (x : Fin k → Fin d → ℝ) :
    shiftK b F x = F fun i => x i - b := rfl

lemma shiftK_tensorS (b : Fin d → ℝ) (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    shiftK b (tensorS f) = tensorS fun i => compSubConstCLM ℝ b (f i) := by
  ext x; rfl

lemma shiftK_appendS (b : Fin d → ℝ) (F : 𝓢(Fin m → Fin d → ℝ, ℝ))
    (G : 𝓢(Fin n → Fin d → ℝ, ℝ)) :
    shiftK b (appendS F G) = appendS (shiftK b F) (shiftK b G) := by
  ext x; rfl

lemma isOrth_one : IsOrth (1 : Matrix (Fin d) (Fin d) ℝ) := by
  change (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1 = 1
  rw [Matrix.transpose_one, one_mul]

lemma euclidK_one (b : Fin d → ℝ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) :
    euclidK isOrth_one b F = shiftK b F := by
  ext x
  rw [euclidK_apply, shiftK_apply]
  simp only [Matrix.transpose_one, Matrix.one_mulVec]

/-- The reflection of all points of a joint test in the plane `{u · z = c}`, for a unit vector
`u`. -/
noncomputable def reflectK (u : Fin d → ℝ) (c : ℝ) :
    𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] 𝓢(Fin k → Fin d → ℝ, ℝ) :=
  euclidK (isOrth_house u) ((2 * c) • u)

lemma house_sub_eq {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (z : Fin d → ℝ) :
    (house u)ᵀ *ᵥ (z - (2 * c) • u) = z - (2 * (u ⬝ᵥ z - c)) • u := by
  rw [house_transpose, house_mulVec, hu]
  ext i
  simp only [dotProduct_sub, dotProduct_smul, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma reflectK_apply {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (x : Fin k → Fin d → ℝ) :
    reflectK u c F x = F fun i => x i - (2 * (u ⬝ᵥ x i - c)) • u := by
  rw [reflectK, euclidK_apply]
  simp only [house_sub_eq hu]

lemma reflectK_tensorS (u : Fin d → ℝ) (c : ℝ) (f : Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    reflectK u c (tensorS f) = tensorS fun i => reflectS u c (f i) := euclidK_tensorS _ _ f

lemma reflectK_reflectK {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ)
    (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : reflectK u c (reflectK u c F) = F := by
  ext x
  rw [reflectK_apply hu, reflectK_apply hu]
  congr 1
  funext i
  ext j
  simp only [dotProduct_sub, dotProduct_smul, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Combinations of products of tests -/

/-- The joint test `∑ j, c j • (f j 1 ⊗ ⋯ ⊗ f j k)`. -/
noncomputable def combo {N : ℕ} (c : Fin N → ℝ) (f : Fin N → Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    𝓢(Fin k → Fin d → ℝ, ℝ) := ∑ j, c j • tensorS (f j)

lemma exists_combo {A : Set (Fin d → ℝ)} {F : 𝓢(Fin k → Fin d → ℝ, ℝ)}
    (hF : F ∈ Submodule.span ℝ {G : 𝓢(Fin k → Fin d → ℝ, ℝ) |
      ∃ f : Fin k → 𝓢(Fin d → ℝ, ℝ), (∀ i z, f i z ≠ 0 → z ∈ A) ∧ tensorS f = G}) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (f : Fin N → Fin k → 𝓢(Fin d → ℝ, ℝ)),
      (∀ j i z, f j i z ≠ 0 → z ∈ A) ∧ combo c f = F := by
  obtain ⟨N, c, g, hg⟩ := Submodule.mem_span_set'.mp hF
  choose f hf hfg using fun j => (g j).2
  exact ⟨N, c, f, hf, by simp only [combo, hfg, hg]⟩

/-- A closed property of joint tests that holds for combinations of products holds always. -/
lemma joint_induction {p : 𝓢(Fin k → Fin d → ℝ, ℝ) → 𝓢(Fin l → Fin d → ℝ, ℝ) → Prop}
    (hp : IsClosed {q : 𝓢(Fin k → Fin d → ℝ, ℝ) × 𝓢(Fin l → Fin d → ℝ, ℝ) | p q.1 q.2})
    (h : ∀ (M N : ℕ) (c : Fin M → ℝ) (e : Fin N → ℝ) (f : Fin M → Fin k → 𝓢(Fin d → ℝ, ℝ))
      (g : Fin N → Fin l → 𝓢(Fin d → ℝ, ℝ)), p (combo c f) (combo e g))
    (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) (G : 𝓢(Fin l → Fin d → ℝ, ℝ)) : p F G := by
  have hF := mem_closure_span_tensorS fat_univ (F := F) fun _ _ _ => Set.mem_univ _
  have hG := mem_closure_span_tensorS fat_univ (F := G) fun _ _ _ => Set.mem_univ _
  have hFG := Set.mk_mem_prod hF hG
  rw [← closure_prod_eq] at hFG
  refine closure_minimal ?_ hp hFG
  rintro ⟨F', G'⟩ ⟨h1, h2⟩
  obtain ⟨M, c, f, -, rfl⟩ := exists_combo h1
  obtain ⟨N, e, g, -, rfl⟩ := exists_combo h2
  exact h M N c e f g

lemma append_combo (L : 𝓢(Fin (k + l) → Fin d → ℝ, ℝ) →L[ℝ] ℝ) {M N : ℕ} (c : Fin M → ℝ)
    (f : Fin M → Fin k → 𝓢(Fin d → ℝ, ℝ)) (e : Fin N → ℝ)
    (g : Fin N → Fin l → 𝓢(Fin d → ℝ, ℝ)) : L (appendS (combo c f) (combo e g)) =
      ∑ i, ∑ j, c i * (e j * L (tensorS (Fin.append (f i) (g j)))) := by
  have h1 : appendB (combo c f) = ∑ i, c i • appendB (n := l) (tensorS (f i)) := by
    simp only [combo, map_sum, map_smul]
  rw [← appendB_apply, h1, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, combo, map_sum, map_sum, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, appendB_apply, appendS_tensorS]

/-- The random variable of a combination, `∑ j, c j ∏ i, T (f j i)`. -/
noncomputable def realize {N : ℕ} (T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ) (c : Fin N → ℝ)
    (f : Fin N → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (X : Test 3 → ℝ) : ℝ := ∑ j, c j * ∏ i, T X (f j i)

section Joint

variable {K : ℝ} {μ : Measure (Test 3 → ℝ)} [IsProbabilityMeasure μ]
  {T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}
  {S : ∀ k : ℕ, 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}

lemma memLp_realize (h : TemperedOSProperties K μ T) {N : ℕ} (c : Fin N → ℝ)
    (f : Fin N → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) : MemLp (realize T c f) 2 μ :=
  memLp_finsetSum _ fun j _ => (h.expMoment.memLp_prod h.version (f j)).const_mul (c j)

/-- The functionals on combinations. -/
lemma schwinger_combo (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {N : ℕ} (c : Fin N → ℝ) (f : Fin N → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) :
    S k (combo c f) = ∫ X, realize T c f X ∂μ := by
  simp only [combo, realize, map_sum, map_smul, hS, smul_eq_mul]
  rw [integral_finsetSum _ fun j _ => (h.expMoment.integrable_prod h.version (f j)).const_mul (c j)]
  simp only [integral_const_mul]

/-- The bilinear forms on combinations. -/
lemma schwinger_append_combo (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {M N : ℕ} (c : Fin M → ℝ) (f : Fin M → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (e : Fin N → ℝ)
    (g : Fin N → Fin l → 𝓢(Fin 3 → ℝ, ℝ)) :
    S (k + l) (appendS (combo c f) (combo e g)) =
      ∫ X, realize T c f X * realize T e g X ∂μ := by
  have e1 : ∀ i j X, c i * (∏ a, T X (f i a)) * (e j * ∏ a, T X (g j a)) =
      c i * (e j * ∏ a, T X (Fin.append (f i) (g j) a)) := fun i j X => by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  have e2 : ∀ i j, Integrable (fun X => c i * (e j * ∏ a, T X (Fin.append (f i) (g j) a))) μ :=
    fun i j => ((h.expMoment.integrable_prod h.version _).const_mul _).const_mul _
  simp only [realize, sum_mul_sum, e1]
  rw [append_combo, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => e2 i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => e2 i j]
  refine sum_congr rfl fun j _ => ?_
  rw [hS, integral_const_mul, integral_const_mul]

omit [IsProbabilityMeasure μ] in
/-- **The `k`-point functions are determined by products of tests.** -/
theorem schwinger_unique
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (S' : 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ)
    (h' : ∀ f : Fin k → 𝓢(Fin 3 → ℝ, ℝ), S' (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ) : S' = S k :=
  clm_ext_tensorS fun f => (h' f).trans (hS k f).symm

omit [IsProbabilityMeasure μ] in
/-- **Permutation symmetry** (E3). -/
theorem schwinger_symmetric
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (σ : Equiv.Perm (Fin k)) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) : S k (permS σ F) = S k F := by
  refine DFunLike.congr_fun (schwinger_unique hS ((S k).comp (permS σ)) fun f => ?_) F
  rw [ContinuousLinearMap.comp_apply, permS_tensorS, hS]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact Equiv.prod_comp σ.symm fun i => T X (f i)

omit [IsProbabilityMeasure μ] in
/-- **Euclidean invariance** (E1). -/
theorem schwinger_euclid (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) (b : Fin 3 → ℝ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) : S k (euclidK hO b F) = S k F := by
  refine DFunLike.congr_fun (schwinger_unique hS ((S k).comp (euclidK hO b)) fun f => ?_) F
  rw [ContinuousLinearMap.comp_apply, euclidK_tensorS, hS]
  have hm : ∀ g : Fin k → 𝓢(Fin 3 → ℝ, ℝ), Measurable fun X i => T X (g i) := fun g =>
    Measurable.of_eval fun i => h.version.measurable (g i)
  have hc : Continuous fun v : Fin k → ℝ => ∏ i, v i :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  have h1 := h.euclid O hO b k f
  have h2 := integral_map (hm fun i => euclidS hO b (f i)).aemeasurable
    (hc.aestronglyMeasurable (μ := μ.map fun X i => T X (euclidS hO b (f i))))
  have h3 := integral_map (hm f).aemeasurable
    (hc.aestronglyMeasurable (μ := μ.map fun X i => T X (f i)))
  rw [← h2, ← h3, h1]

omit [IsProbabilityMeasure μ] in
lemma schwinger_shift (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (b : Fin 3 → ℝ) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) : S k (shiftK b F) = S k F := by
  rw [← euclidK_one, schwinger_euclid h hS]

lemma schwinger_append_comm (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)) :
    S (k + l) (appendS F G) = S (l + k) (appendS G F) := by
  refine joint_induction (p := fun F G => S (k + l) (appendS F G) = S (l + k) (appendS G F))
    (isClosed_eq (continuous_appendS _) ((continuous_appendS (S (l + k))).comp continuous_swap))
    (fun M N c e f g => ?_) F G
  rw [schwinger_append_combo h hS, schwinger_append_combo h hS]
  exact integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)

/-- `S (2k) (ΘF ⊗ G)` is symmetric in `F` and `G`. -/
theorem schwinger_reflection_symmetric (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ))
    (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)) :
    S (k + l) (appendS (reflectK u c F) G) = S (l + k) (appendS (reflectK u c G) F) := by
  rw [← schwinger_euclid h hS (isOrth_house u) ((2 * c) • u) (appendS (reflectK u c F) G),
    euclidK_appendS]
  change S (k + l) (appendS (reflectK u c (reflectK u c F)) (reflectK u c G)) = _
  rw [reflectK_reflectK hu, schwinger_append_comm h hS]

/-! ## The Cauchy–Schwarz inequality -/

lemma schwinger_append_self_nonneg (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) : 0 ≤ S (k + k) (appendS F F) := by
  refine joint_induction (p := fun F (_ : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) => 0 ≤ S (k + k) (appendS F F))
    (isClosed_le continuous_const ((continuous_appendS (S (k + k))).comp
      (continuous_fst.prodMk continuous_fst))) (fun M N c e f g => ?_) F F
  rw [schwinger_append_combo h hS]
  exact integral_nonneg fun X => mul_self_nonneg _

/-- **The Cauchy–Schwarz inequality** for joint tests. -/
theorem sq_append_le (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)) :
    S (k + l) (appendS F G) ^ 2 ≤ S (k + k) (appendS F F) * S (l + l) (appendS G G) := by
  refine joint_induction (p := fun F G => S (k + l) (appendS F G) ^ 2 ≤
      S (k + k) (appendS F F) * S (l + l) (appendS G G))
    (isClosed_le ((continuous_appendS _).pow 2)
      (((continuous_appendS (S (k + k))).comp (continuous_fst.prodMk continuous_fst)).mul
        ((continuous_appendS (S (l + l))).comp (continuous_snd.prodMk continuous_snd))))
    (fun M N c e f g => ?_) F G
  simp only [schwinger_append_combo h hS]
  have h1 := memLp_realize h c f
  have h2 := memLp_realize h e g
  have key : ∀ {Y Z : (Test 3 → ℝ) → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ),
      ⟪hY.toLp Y, hZ.toLp Z⟫_ℝ = ∫ X, Y X * Z X ∂μ := fun {Y Z} hY hZ => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hY.coeFn_toLp, hZ.coeFn_toLp] with X h3 h4
    rw [h3, h4, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← key h1 h2, ← key h1 h1, ← key h2 h2, sq]
  exact real_inner_mul_inner_self_le _ _

lemma abs_append_le (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)) (b : Fin 3 → ℝ) :
    |S (k + l) (appendS F (shiftK b G))| ≤
      √(S (k + k) (appendS F F) * S (l + l) (appendS G G)) := by
  refine Real.abs_le_sqrt ((sq_append_le h hS F (shiftK b G)).trans_eq ?_)
  rw [← shiftK_appendS, schwinger_shift h hS]

/-! ## Reflection positivity -/

omit [IsProbabilityMeasure μ] in
/-- `reflectionPositive` for finite families with any index type. -/
lemma rp_fintype (h : TemperedOSProperties K μ T) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ)
    {ι : Type*} [Finite ι] {f : ι → 𝓢(Fin 3 → ℝ, ℝ)} (hf : ∀ i z, f i z ≠ 0 → c ≤ u ⬝ᵥ z)
    {G : (ι → ℝ) → ℝ} (hG : Measurable G) (hG2 : MemLp (fun X => G fun i => T X (f i)) 2 μ) :
    0 ≤ ∫ X, G (fun i => T X (reflectS u c (f i))) * G (fun i => T X (f i)) ∂μ := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have h1 := h.reflectionPositive u hu c (Fintype.card ι) (fun j => f (e.symm j))
    (fun j z hz => hf _ z hz) (fun v => (G fun i => v (e i) : ℂ))
    (Complex.measurable_ofReal.comp (hG.comp (Measurable.of_eval fun i =>
      measurable_pi_apply (e i))))
    (by simp only [Equiv.symm_apply_apply]; exact hG2.ofReal)
  simp only [Equiv.symm_apply_apply, Complex.conj_ofReal, ← Complex.ofReal_mul] at h1
  rw [integral_complex_ofReal] at h1
  exact Complex.zero_le_real.mp h1

lemma reflectK_combo (u : Fin d → ℝ) (c : ℝ) {N : ℕ} (a : Fin N → ℝ)
    (f : Fin N → Fin k → 𝓢(Fin d → ℝ, ℝ)) :
    reflectK u c (combo a f) = combo a fun j i => reflectS u c (f j i) := by
  simp only [combo, map_sum, map_smul, reflectK_tensorS]

/-- **Reflection positivity on joint tests** (E2). -/
theorem schwinger_reflection_positive (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) {N : ℕ}
    (F : ∀ n : Fin N, 𝓢(Fin n → Fin 3 → ℝ, ℝ))
    (hF : ∀ n x, F n x ≠ 0 → ∀ i, c ≤ u ⬝ᵥ x i) :
    0 ≤ ∑ m : Fin N, ∑ n : Fin N, S (m + n) (appendS (reflectK u c (F m)) (F n)) := by
  let V : ∀ n : Fin N, Set 𝓢(Fin n → Fin 3 → ℝ, ℝ) := fun n =>
    (Submodule.span ℝ {G : 𝓢(Fin n → Fin 3 → ℝ, ℝ) | ∃ f : Fin n → 𝓢(Fin 3 → ℝ, ℝ),
      (∀ i z, f i z ≠ 0 → z ∈ {z : Fin 3 → ℝ | c ≤ u ⬝ᵥ z}) ∧ tensorS f = G} :
        Set 𝓢(Fin n → Fin 3 → ℝ, ℝ))
  have hcl : IsClosed {F : ∀ n : Fin N, 𝓢(Fin n → Fin 3 → ℝ, ℝ) |
      0 ≤ ∑ m : Fin N, ∑ n : Fin N, S (m + n) (appendS (reflectK u c (F m)) (F n))} :=
    isClosed_le continuous_const (continuous_finsetSum _ fun m _ => continuous_finsetSum _
      fun n _ => (continuous_appendS (S (m + n))).comp
        (((reflectK u c).continuous.comp (continuous_apply m)).prodMk (continuous_apply n)))
  have hmem : F ∈ closure (Set.pi Set.univ V) := by
    rw [closure_pi_set]
    exact fun n _ => mem_closure_span_tensorS (fat_halfSpace hu c) (hF n)
  refine closure_minimal (fun F' hF' => ?_) hcl hmem
  -- combinations of products
  choose M a f hf hfF using fun n => exists_combo (hF' n (Set.mem_univ n))
  let ι := Σ n : Fin N, Fin (M n) × Fin n
  let G : (ι → ℝ) → ℝ := fun v => ∑ n, ∑ j, a n j * ∏ i, v ⟨n, j, i⟩
  have hGm : Measurable G := Finset.measurable_fun_sum _ fun n _ =>
    Finset.measurable_fun_sum _ fun j _ => (Finset.measurable_fun_prod
      (f := fun (i : Fin n) (v : ι → ℝ) => v ⟨n, j, i⟩) _
      fun i _ => measurable_pi_apply _).const_mul _
  have hG2 : MemLp (fun X => G fun p : ι => T X (f p.1 p.2.1 p.2.2)) 2 μ :=
    memLp_finsetSum _ fun n _ => memLp_realize h (a n) (f n)
  have h1 := rp_fintype h hu c (f := fun p : ι => f p.1 p.2.1 p.2.2)
    (fun p z hz => hf p.1 p.2.1 p.2.2 z hz) hGm hG2
  refine h1.trans_eq ?_
  have h2 : ∀ X, G (fun p : ι => T X (reflectS u c (f p.1 p.2.1 p.2.2))) *
      G (fun p : ι => T X (f p.1 p.2.1 p.2.2)) =
      ∑ m, ∑ n, realize T (a m) (fun j i => reflectS u c (f m j i)) X * realize T (a n) (f n) X :=
    fun X => sum_mul_sum _ _ _ _
  have h3 : ∀ m n, Integrable (fun X => realize T (a m) (fun j i => reflectS u c (f m j i)) X *
      realize T (a n) (f n) X) μ := fun m n =>
    (memLp_realize h (a m) fun j i => reflectS u c (f m j i)).integrable_mul
      (memLp_realize h (a n) (f n))
  simp only [h2]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => h3 m n]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ => h3 m n]
  refine sum_congr rfl fun n _ => ?_
  rw [← hfF m, ← hfF n, reflectK_combo, schwinger_append_combo h hS]

/-! ## Clustering -/

omit [IsProbabilityMeasure μ] in
/-- Clustering for combinations of products. -/
lemma clustering_combo (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    {M N : ℕ} (c : Fin M → ℝ) (f : Fin M → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (e : Fin N → ℝ)
    (g : Fin N → Fin l → 𝓢(Fin 3 → ℝ, ℝ)) :
    Tendsto (fun b => S (k + l) (appendS (combo c f) (shiftK b (combo e g))))
      (cocompact (Fin 3 → ℝ)) (𝓝 (S k (combo c f) * S l (combo e g))) := by
  have h1 : ∀ b, shiftK b (combo e g) = combo e fun j a => compSubConstCLM ℝ b (g j a) :=
    fun b => by simp only [combo, map_sum, map_smul, shiftK_tensorS]
  have h2 : S k (combo c f) * S l (combo e g) = ∑ i, ∑ j, c i * (e j *
      ((∫ X, ∏ a, T X (f i a) ∂μ) * ∫ X, ∏ a, T X (g j a) ∂μ)) := by
    simp only [combo, map_sum, map_smul, hS, smul_eq_mul, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h1, h2, append_combo, hS, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((h.clustering k l (f i) (g j)).const_mul (e j)).const_mul (c i)

/-- **Clustering on joint tests** (E4). -/
theorem schwinger_clustering (h : TemperedOSProperties K μ T)
    (hS : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)) :
    Tendsto (fun b => S (k + l) (appendS F (shiftK b G))) (cocompact (Fin 3 → ℝ))
      (𝓝 (S k F * S l G)) := by
  -- the error made by replacing `(F, G)` by `(F', G')`, uniform in `b`
  let D : ∀ k : ℕ, 𝓢(Fin k → Fin 3 → ℝ, ℝ) → ℝ := fun k F => S (k + k) (appendS F F)
  have hD : ∀ k, Continuous (D k) := fun k =>
    (continuous_appendS (S (k + k))).comp (continuous_id.prodMk continuous_id)
  have hD0 : ∀ k, D k 0 = 0 := fun k => by
    change S (k + k) (appendB 0 0) = 0
    rw [map_zero, map_zero]
  let err : 𝓢(Fin k → Fin 3 → ℝ, ℝ) × 𝓢(Fin l → Fin 3 → ℝ, ℝ) → ℝ := fun q =>
    √(D k (F - q.1) * D l G) + √(D k q.1 * D l (G - q.2)) + |S k q.1 * S l q.2 - S k F * S l G|
  have herr : Continuous err := by
    have c1 : Continuous fun q : 𝓢(Fin k → Fin 3 → ℝ, ℝ) × 𝓢(Fin l → Fin 3 → ℝ, ℝ) =>
      D k (F - q.1) := (hD k).comp (continuous_const.sub continuous_fst)
    have c2 : Continuous fun q : 𝓢(Fin k → Fin 3 → ℝ, ℝ) × 𝓢(Fin l → Fin 3 → ℝ, ℝ) =>
      D l (G - q.2) := (hD l).comp (continuous_const.sub continuous_snd)
    have c3 := (hD k).comp (continuous_fst (X := 𝓢(Fin k → Fin 3 → ℝ, ℝ))
      (Y := 𝓢(Fin l → Fin 3 → ℝ, ℝ)))
    have c4 := (S k).continuous.comp (continuous_fst (X := 𝓢(Fin k → Fin 3 → ℝ, ℝ))
      (Y := 𝓢(Fin l → Fin 3 → ℝ, ℝ)))
    have c5 := (S l).continuous.comp (continuous_snd (X := 𝓢(Fin k → Fin 3 → ℝ, ℝ))
      (Y := 𝓢(Fin l → Fin 3 → ℝ, ℝ)))
    exact (((c1.mul continuous_const).sqrt).add ((c3.mul c2).sqrt)).add
      (((c4.mul c5).sub continuous_const).abs)
  have herr0 : err (F, G) = 0 := by simp [err, hD0]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  -- a combination with a small error
  obtain ⟨M, N, c, e, f, g, hsmall⟩ : ∃ (M N : ℕ) (c : Fin M → ℝ) (e : Fin N → ℝ)
      (f : Fin M → Fin k → 𝓢(Fin 3 → ℝ, ℝ)) (g : Fin N → Fin l → 𝓢(Fin 3 → ℝ, ℝ)),
      err (combo c f, combo e g) < ε / 2 := by
    by_contra hcon
    push Not at hcon
    have := joint_induction (p := fun F' G' => ε / 2 ≤ err (F', G'))
      (isClosed_le continuous_const herr) hcon F G
    rw [herr0] at this
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (clustering_combo h hS c f e g) (ε / 2) (by positivity)]
    with b hb
  set F' := combo c f
  set G' := combo e g
  rw [Real.dist_eq] at hb ⊢
  have e1 : S (k + l) (appendS F (shiftK b G)) = S (k + l) (appendS (F - F') (shiftK b G)) +
      S (k + l) (appendS F' (shiftK b (G - G'))) + S (k + l) (appendS F' (shiftK b G')) := by
    simp only [← appendB_apply, map_sub, LinearMap.sub_apply]
    ring
  have b1 := abs_append_le h hS (F - F') G b
  have b2 := abs_append_le h hS F' (G - G') b
  have hs : √(D k (F - F') * D l G) + √(D k F' * D l (G - G')) +
    |S k F' * S l G' - S k F * S l G| < ε / 2 := hsmall
  rw [e1]
  calc _ = |S (k + l) (appendS (F - F') (shiftK b G)) + S (k + l) (appendS F' (shiftK b (G - G'))) +
        (S k F' * S l G' - S k F * S l G) +
          (S (k + l) (appendS F' (shiftK b G')) - S k F' * S l G')| := by congr 1; ring
    _ ≤ |S (k + l) (appendS (F - F') (shiftK b G))| + |S (k + l) (appendS F' (shiftK b (G - G')))| +
        |S k F' * S l G' - S k F * S l G| +
          |S (k + l) (appendS F' (shiftK b G')) - S k F' * S l G'| :=
        (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
          (add_le_add_left (abs_add_le _ _) _)) _)
    _ < ε := by
        have b1' : |S (k + l) (appendS (F - F') (shiftK b G))| ≤ √(D k (F - F') * D l G) := b1
        have b2' : |S (k + l) (appendS F' (shiftK b (G - G')))| ≤ √(D k F' * D l (G - G')) := b2
        linarith

end Joint

/-! ## The theorem -/

/-- **The Osterwalder–Schrader properties of the `k`-point functions on joint tests**, for the
functionals `S k` on the Schwartz space of `(ℝ³)^k` of a random tempered distribution `T`. -/
structure JointSchwingerProperties (α : ℝ) (μ : Measure (Test 3 → ℝ))
    (T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ)
    (S : ∀ k : ℕ, 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ) : Prop where
  /-- `S k` is the `k`-point function of `T`. -/
  product : ∀ (k : ℕ) (f : Fin k → 𝓢(Fin 3 → ℝ, ℝ)), S k (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ
  /-- It is determined by its values on products of tests. -/
  unique : ∀ (k : ℕ) (S' : 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ),
    (∀ f : Fin k → 𝓢(Fin 3 → ℝ, ℝ), S' (tensorS f) = ∫ X, ∏ i, T X (f i) ∂μ) → S' = S k
  /-- Linear growth (E0'). -/
  growth : ∀ (k : ℕ) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)),
    |S k F| ≤ α * (k.factorial : ℝ) ^ 26 * schwartzNorm (24 * k) F
  /-- Euclidean invariance (E1), with `euclidK hO b F x = F (Oᵀ(x₁ - b), …, Oᵀ(x_k - b))`. -/
  euclid : ∀ (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : IsOrth O) (b : Fin 3 → ℝ) (k : ℕ)
    (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)), S k (euclidK hO b F) = S k F
  /-- Reflection positivity (E2) in every plane `{u · z = c}`, for finite sequences of joint tests
  `F n` on `(ℝ³)^n`, `n < N`, supported on the side `{c ≤ u · z}`. -/
  reflectionPositive : ∀ (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → ∀ (c : ℝ) (N : ℕ)
    (F : ∀ n : Fin N, 𝓢(Fin n → Fin 3 → ℝ, ℝ)), (∀ n x, F n x ≠ 0 → ∀ i, c ≤ u ⬝ᵥ x i) →
    0 ≤ ∑ m : Fin N, ∑ n : Fin N, S (m + n) (appendS (reflectK u c (F m)) (F n))
  /-- The form in (E2) is symmetric, so that it extends to complex tests. -/
  reflectionSymmetric : ∀ (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → ∀ (c : ℝ) (m n : ℕ)
    (F : 𝓢(Fin m → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin n → Fin 3 → ℝ, ℝ)),
    S (m + n) (appendS (reflectK u c F) G) = S (n + m) (appendS (reflectK u c G) F)
  /-- Permutation symmetry (E3), with `permS σ F x = F (x ∘ σ)`. -/
  symmetric : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)),
    S k (permS σ F) = S k F
  /-- Clustering (E4), with `shiftK b G x = G (x₁ - b, …, x_l - b)`. -/
  clustering : ∀ (k l : ℕ) (F : 𝓢(Fin k → Fin 3 → ℝ, ℝ)) (G : 𝓢(Fin l → Fin 3 → ℝ, ℝ)),
    Tendsto (fun b => S (k + l) (appendS F (shiftK b G))) (cocompact (Fin 3 → ℝ))
      (𝓝 (S k F * S l G))

/-- Reflection positivity for complex joint tests `F n = A n + i B n`. The summand is
`S (m + n) (conj (ΘF_m) ⊗ F_n)`, with `S` extended to complex tests by linearity. -/
theorem JointSchwingerProperties.reflectionPositive_complex {α : ℝ} {μ : Measure (Test 3 → ℝ)}
    {T : (Test 3 → ℝ) → 𝓢(Fin 3 → ℝ, ℝ) →L[ℝ] ℝ} {S : ∀ k : ℕ, 𝓢(Fin k → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ}
    (h : JointSchwingerProperties α μ T S) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) {N : ℕ}
    (A B : ∀ n : Fin N, 𝓢(Fin n → Fin 3 → ℝ, ℝ)) (hA : ∀ n x, A n x ≠ 0 → ∀ i, c ≤ u ⬝ᵥ x i)
    (hB : ∀ n x, B n x ≠ 0 → ∀ i, c ≤ u ⬝ᵥ x i) :
    0 ≤ ∑ m : Fin N, ∑ n : Fin N,
      (((S (m + n) (appendS (reflectK u c (A m)) (A n)) +
        S (m + n) (appendS (reflectK u c (B m)) (B n)) : ℝ) : ℂ) + Complex.I *
      ((S (m + n) (appendS (reflectK u c (A m)) (B n)) -
        S (m + n) (appendS (reflectK u c (B m)) (A n)) : ℝ) : ℂ)) := by
  have h1 : ∑ m : Fin N, ∑ n : Fin N, S (m + n) (appendS (reflectK u c (A m)) (B n)) =
      ∑ m : Fin N, ∑ n : Fin N, S (m + n) (appendS (reflectK u c (B m)) (A n)) := by
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => h.reflectionSymmetric u hu c _ _ _ _
  have h2 := add_nonneg (h.reflectionPositive u hu c N A hA) (h.reflectionPositive u hu c N B hB)
  simp only [sum_add_distrib, ← mul_sum, ← Complex.ofReal_sum, sum_sub_distrib]
  rw [h1, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
  exact Complex.zero_le_real.mpr h2

/-- **Every limit field of the critical 3D Ising model has `k`-point functions with the
Osterwalder–Schrader properties on all joint tests.** The constants `K` and `α` are common to all
limit fields. Every sequence of scales has a subsequence with a limit field
(`exists_isFieldLimit`). -/
theorem limitField_joint : ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
    ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)}, IsFieldLimit φ μ →
      Tendsto φ atTop atTop → ∃ T S, TemperedOSProperties K (μ : Measure (Test 3 → ℝ)) T ∧
        JointSchwingerProperties α (μ : Measure (Test 3 → ℝ)) T S := by
  obtain ⟨K, hK, h1⟩ := limitField_tempered
  obtain ⟨α, hα, h2⟩ := limitField_schwinger
  refine ⟨K, α, hK, hα, fun {φ μ} h hφ => ?_⟩
  obtain ⟨T, hT⟩ := h1 h hφ
  obtain ⟨S, hS, hgrow⟩ := h2 h hφ T hT.version
  exact ⟨T, S, hT,
    { product := hS
      unique := fun k S' h' => schwinger_unique hS S' h'
      growth := hgrow
      euclid := fun O hO b k F => schwinger_euclid hT hS hO b F
      reflectionPositive := fun u hu c N F hF => schwinger_reflection_positive hT hS hu c F hF
      reflectionSymmetric := fun u hu c m n F G => schwinger_reflection_symmetric hT hS hu c F G
      symmetric := fun k σ F => schwinger_symmetric hS σ F
      clustering := fun k l F G => schwinger_clustering hT hS F G }⟩

end StatMech.Ising.Scaling.Field
