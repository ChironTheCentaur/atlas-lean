/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Danzer–Grünbaum theorem (Erdős Problem 224)

Every set of $2^d + 1$ points in $\mathbb{R}^d$ determines at least one obtuse angle
(Danzer and Grünbaum, *Über zwei Probleme bezüglich konvexer Körper von P. Erdős und von
V. L. Klee*, Math. Z. 79 (1962), 95–99).

The proof passes to the linear span $W$ of the translated point set $A - a_0$, takes its
convex hull $K \subseteq W$, and considers the half-homothets $K_a = \frac{1}{2}(a + K)$
for $a \in A - a_0$. Absence of obtuse angles forces each $K_a \cap K_b$ ($a \neq b$) to
lie in the bisecting hyperplane orthogonal to $b - a$, which has Haar measure zero in $W$.
Comparing the Haar measure of $\bigcup_a K_a \subseteq K$ yields $|A| \cdot 2^{-\dim W}
\cdot \mu(K) \le \mu(K)$, whence $|A| \le 2^{\dim W} \le 2^d$.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.DanzerGrunbaum

open scoped RealInnerProductSpace Pointwise
open MeasureTheory

private lemma nonneg_inner_of_not_obtuse {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hno : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ¬ (Real.pi / 2 < EuclideanGeometry.angle y x z)) :
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪y - x, z - x⟫ := by
  intro x hx y hy z hz
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hxz : x = z
  · subst hxz; simp
  by_cases hyz : y = z
  · subst hyz; exact real_inner_self_nonneg
  have hle : EuclideanGeometry.angle y x z ≤ Real.pi / 2 :=
    le_of_not_gt (hno x hx y hy z hz hxy hxz hyz)
  have hnonneg : 0 ≤ EuclideanGeometry.angle y x z :=
    InnerProductGeometry.angle_nonneg _ _
  have hcos : 0 ≤ Real.cos (EuclideanGeometry.angle y x z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
  have hmul := InnerProductGeometry.cos_angle_mul_norm_mul_norm (y -ᵥ x) (z -ᵥ x)
  change Real.cos (EuclideanGeometry.angle y x z) * (‖y - x‖ * ‖z - x‖) = ⟪y - x, z - x⟫ at hmul
  rw [← hmul]
  exact mul_nonneg hcos (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma convex_inner_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a c : W) : Convex ℝ {p : W | ⟪p - a, c - a⟫ ≤ ⟪c - a, c - a⟫} := by
  intro p hp q hq u v hu hv huv
  change ⟪(u • p + v • q) - a, c - a⟫ ≤ ⟪c - a, c - a⟫
  have hsub : (u • p + v • q) - a = u • (p - a) + v • (q - a) := by
    calc (u • p + v • q) - a = (u • p + v • q) - (u + v) • a := by rw [huv, one_smul]
      _ = u • (p - a) + v • (q - a) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc u * ⟪p - a, c - a⟫ + v * ⟪q - a, c - a⟫
      ≤ u * ⟪c - a, c - a⟫ + v * ⟪c - a, c - a⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
    _ = (u + v) * ⟪c - a, c - a⟫ := by ring
    _ = ⟪c - a, c - a⟫ := by rw [huv, one_mul]

private lemma inner_le_of_mem_convexHull {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {B : Finset W}
    (hnonneg : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, 0 ≤ ⟪y - x, z - x⟫)
    {a c p : W} (ha : a ∈ B) (hc : c ∈ B) (hp : p ∈ convexHull ℝ (B : Set W)) :
    ⟪p - a, c - a⟫ ≤ ⟪c - a, c - a⟫ := by
  have hsub : (B : Set W) ⊆ {q : W | ⟪q - a, c - a⟫ ≤ ⟪c - a, c - a⟫} := by
    intro z hz
    change ⟪z - a, c - a⟫ ≤ ⟪c - a, c - a⟫
    have h1 : 0 ≤ ⟪z - c, a - c⟫ := hnonneg c hc z hz a ha
    have h2 : ⟪z - a, c - a⟫ = ⟪c - a, c - a⟫ - ⟪z - c, a - c⟫ := by
      have hza : z - a = (c - a) + (z - c) := by abel
      have hac : a - c = -(c - a) := by abel
      rw [hza, inner_add_left, hac, inner_neg_right]
      ring
    linarith
  exact convexHull_min hsub (convex_inner_le a c) hp

private lemma homothet_inter_subset_hyperplane {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {B : Finset W}
    (hnonneg : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, 0 ≤ ⟪y - x, z - x⟫)
    {a c : W} (ha : a ∈ B) (hc : c ∈ B) :
    ((2⁻¹ : ℝ) • (a +ᵥ convexHull ℝ (B : Set W))) ∩
        ((2⁻¹ : ℝ) • (c +ᵥ convexHull ℝ (B : Set W))) ⊆
      ((2⁻¹ : ℝ) • (a + c)) +ᵥ (LinearMap.ker (innerSL ℝ (c - a)).toLinearMap : Set W) := by
  intro q ⟨hqa, hqc⟩
  rcases hqa with ⟨w₁, ⟨p, hp, rfl⟩, rfl⟩
  rcases hqc with ⟨w₂, ⟨p', hp', rfl⟩, hqeq⟩
  have h1 : ⟪p - a, c - a⟫ ≤ ⟪c - a, c - a⟫ :=
    inner_le_of_mem_convexHull hnonneg ha hc hp
  have h2 : ⟪p' - c, a - c⟫ ≤ ⟪a - c, a - c⟫ :=
    inner_le_of_mem_convexHull hnonneg hc ha hp'
  have hq1 : ⟪(2⁻¹ : ℝ) • (a + p) - a, c - a⟫ ≤ (2⁻¹ : ℝ) * ⟪c - a, c - a⟫ := by
    have hsub : (2⁻¹ : ℝ) • (a + p) - a = (2⁻¹ : ℝ) • (p - a) := by
      rw [smul_add, smul_sub]; module
    rw [hsub, real_inner_smul_left]
    linarith
  have hq2 : (2⁻¹ : ℝ) * ⟪c - a, c - a⟫ ≤ ⟪(2⁻¹ : ℝ) • (c + p') - a, c - a⟫ := by
    have hsub : (2⁻¹ : ℝ) • (c + p') - a = (c - a) + (2⁻¹ : ℝ) • (p' - c) := by
      rw [smul_add, smul_sub]; module
    have hac : a - c = -(c - a) := by abel
    have hself : ⟪a - c, a - c⟫ = ⟪c - a, c - a⟫ := by
      rw [hac, inner_neg_left, inner_neg_right, neg_neg]
    have hneg : ⟪p' - c, c - a⟫ = -⟪p' - c, a - c⟫ := by rw [hac, inner_neg_right]; ring
    rw [hsub, inner_add_left, real_inner_smul_left, hneg]
    linarith
  have hq_mid : ⟪(2⁻¹ : ℝ) • (a + p) - (2⁻¹ : ℝ) • (a + c), c - a⟫ = 0 := by
    have hdiff : (2⁻¹ : ℝ) • (a + p) - (2⁻¹ : ℝ) • (a + c) =
        ((2⁻¹ : ℝ) • (a + p) - a) - (2⁻¹ : ℝ) • (c - a) := by
      rw [smul_add, smul_add, smul_sub]; module
    rw [hdiff, inner_sub_left, real_inner_smul_left]
    have hqa_eq : ⟪(2⁻¹ : ℝ) • (a + p) - a, c - a⟫ = (2⁻¹ : ℝ) * ⟪c - a, c - a⟫ := by
      have hqeq' : (2⁻¹ : ℝ) • (c + p') = (2⁻¹ : ℝ) • (a + p) := hqeq
      have hq2' : (2⁻¹ : ℝ) * ⟪c - a, c - a⟫ ≤ ⟪(2⁻¹ : ℝ) • (a + p) - a, c - a⟫ := by
        rw [← hqeq']
        exact hq2
      linarith
    linarith
  refine ⟨(2⁻¹ : ℝ) • (a + p) - (2⁻¹ : ℝ) • (a + c), ?_, ?_⟩
  · change innerSL ℝ (c - a) ((2⁻¹ : ℝ) • (a + p) - (2⁻¹ : ℝ) • (a + c)) = 0
    rw [innerSL_apply_apply, real_inner_comm]
    exact hq_mid
  · simp [vadd_eq_add]

private lemma card_le_two_pow_of_nonneg_inner_span_top {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {B : Finset W} (h0 : (0 : W) ∈ B) (hspan : Submodule.span ℝ (B : Set W) = ⊤)
    (hnonneg : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, 0 ≤ ⟪y - x, z - x⟫) :
    B.card ≤ 2 ^ Module.finrank ℝ W := by
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  obtain ⟨s, hsB, hsspan, hsli⟩ := exists_linearIndependent ℝ (B : Set W)
  have hsfin : s.Finite := B.finite_toSet.subset hsB
  have _ : Fintype s := hsfin.fintype
  let b : Module.Basis s ℝ W :=
    Module.Basis.mk hsli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsspan, hspan])
  let μ : Measure W := b.addHaar
  let K : Set W := convexHull ℝ (B : Set W)
  have hK_compact : IsCompact K := B.finite_toSet.isCompact_convexHull ℝ
  have hK_lt_top : μ K < ⊤ := hK_compact.measure_lt_top
  -- Show `0 < μ K` via an open box inside the simplex spanned by `0` and `b`.
  let N : ℝ := (Fintype.card s : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let U : Set W := ⋂ i : s, (fun w : W ↦ b.repr w i) ⁻¹' Set.Ioo (0 : ℝ) (1 / N)
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : Continuous (fun w : W ↦ b.repr w i) :=
      ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
    exact isOpen_Ioo.preimage hcont
  have hU_nonempty : U.Nonempty := by
    refine ⟨b.equivFun.symm (fun _ ↦ 1 / (2 * N)), ?_⟩
    rw [Set.mem_iInter]
    intro i
    change b.repr (b.equivFun.symm (fun _ ↦ 1 / (2 * N))) i ∈ Set.Ioo (0 : ℝ) (1 / N)
    have hval : b.repr (b.equivFun.symm (fun _ ↦ 1 / (2 * N))) i = 1 / (2 * N) := by
      change (b.equivFun (b.equivFun.symm (fun _ ↦ 1 / (2 * N)))) i = 1 / (2 * N)
      rw [LinearEquiv.apply_symm_apply]
    rw [hval]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) hN_pos]
    linarith
  have hU_sub : U ⊆ K := by
    intro w hw
    rw [Set.mem_iInter] at hw
    let wt : Option s → ℝ := fun o ↦
      match o with
      | none => 1 - ∑ i : s, b.repr w i
      | some i => b.repr w i
    let pts : Option s → W := fun o ↦
      match o with
      | none => 0
      | some i => b i
    have hsum_lt : ∑ i : s, b.repr w i < 1 := by
      calc ∑ i : s, b.repr w i
          ≤ ∑ _i : s, (1 / N) := Finset.sum_le_sum fun i _ ↦ (hw i).2.le
        _ = (Fintype.card s : ℝ) * (1 / N) := by simp
        _ = (Fintype.card s : ℝ) / ((Fintype.card s : ℝ) + 1) := by ring
        _ < 1 := by rw [div_lt_one hN_pos]; linarith
    have hwt_nonneg : ∀ o ∈ (Finset.univ : Finset (Option s)), 0 ≤ wt o := by
      intro o _
      cases o with
      | none => change 0 ≤ 1 - ∑ i : s, b.repr w i; linarith
      | some i => exact (hw i).1.le
    have hwt_sum : ∑ o : Option s, wt o = 1 := by
      rw [Fintype.sum_option]
      change (1 - ∑ i : s, b.repr w i) + ∑ i : s, b.repr w i = 1
      ring
    have hpts_mem : ∀ o ∈ (Finset.univ : Finset (Option s)), pts o ∈ (B : Set W) := by
      intro o _
      cases o with
      | none => exact h0
      | some i =>
        change b i ∈ (B : Set W)
        rw [Module.Basis.mk_apply]
        exact hsB i.2
    have hcm : (Finset.univ : Finset (Option s)).centerMass wt pts = w := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, Fintype.sum_option]
      change (1 - ∑ i : s, b.repr w i) • (0 : W) + ∑ i : s, b.repr w i • b i = w
      rw [smul_zero, zero_add]
      exact b.sum_repr w
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ hwt_nonneg (by linarith) hpts_mem
  have hK_pos : 0 < μ K := lt_of_lt_of_le (hU_open.measure_pos μ hU_nonempty) (measure_mono hU_sub)
  -- Half-homothets `K_a = 2⁻¹ • (a +ᵥ K)` are contained in `K`, pairwise a.e.-disjoint,
  -- and each has measure `2^(-finrank W) * μ K`.
  let Kh : W → Set W := fun a ↦ (2⁻¹ : ℝ) • (a +ᵥ K)
  have hKh_sub : ∀ a ∈ B, Kh a ⊆ K := by
    intro a ha q hq
    rcases hq with ⟨w, ⟨p, hp, rfl⟩, rfl⟩
    have haK : a ∈ K := subset_convexHull ℝ (B : Set W) ha
    have hconv := convex_convexHull ℝ (B : Set W) haK hp
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
    simpa [vadd_eq_add, smul_add] using hconv
  have hKh_meas : ∀ a ∈ B, NullMeasurableSet (Kh a) μ := by
    intro a _
    have hcomp : IsCompact (Kh a) :=
      (hK_compact.image (continuous_const_vadd a)).image (continuous_const_smul (2⁻¹ : ℝ))
    exact hcomp.measurableSet.nullMeasurableSet
  have hKh_disj : Set.Pairwise (B : Set W) (fun a c ↦ AEDisjoint μ (Kh a) (Kh c)) := by
    intro a ha c hc hac
    change μ (Kh a ∩ Kh c) = 0
    have hsub := homothet_inter_subset_hyperplane hnonneg ha hc
    have hne : LinearMap.ker (innerSL ℝ (c - a)).toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : c - a ∈ LinearMap.ker (innerSL ℝ (c - a)).toLinearMap :=
        htop.symm ▸ Submodule.mem_top
      have hzero : ⟪c - a, c - a⟫ = 0 := by
        rw [LinearMap.mem_ker] at hmem
        exact (innerSL_apply_apply ℝ (c - a) (c - a)).symm.trans hmem
      exact hac (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
    have hker : μ (LinearMap.ker (innerSL ℝ (c - a)).toLinearMap : Set W) = 0 :=
      Measure.addHaar_submodule μ _ hne
    have htr :
        μ (((2⁻¹ : ℝ) • (a + c)) +ᵥ
            (LinearMap.ker (innerSL ℝ (c - a)).toLinearMap : Set W)) = 0 := by
      rw [measure_vadd, hker]
    exact measure_mono_null hsub htr
  have hKh_vol : ∀ a ∈ B,
      μ (Kh a) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W) * μ K := by
    intro a _
    change μ ((2⁻¹ : ℝ) • (a +ᵥ K)) = _
    rw [Measure.addHaar_smul_of_nonneg μ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (a +ᵥ K), measure_vadd]
  have hvol_ineq :
      (B.card : ENNReal) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W) * μ K ≤ μ K := by
    calc (B.card : ENNReal) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W) * μ K
        = ∑ _a ∈ B, (ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W) * μ K) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ a ∈ B, μ (Kh a) := Finset.sum_congr rfl fun a ha ↦ (hKh_vol a ha).symm
      _ = μ (⋃ a ∈ B, Kh a) := (measure_biUnion_finset₀ hKh_disj hKh_meas).symm
      _ ≤ μ K := measure_mono (Set.iUnion₂_subset hKh_sub)
  have hreal : (B.card : ℝ) * (2⁻¹ : ℝ) ^ Module.finrank ℝ W ≤ 1 := by
    have h1 : μ K * ((B.card : ENNReal) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W)) ≤
        μ K * 1 := by simpa [mul_comm] using hvol_ineq
    have h2 : (B.card : ENNReal) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ Module.finrank ℝ W) ≤ 1 :=
      (ENNReal.mul_le_mul_iff_right hK_pos.ne' hK_lt_top.ne).mp h1
    have h3 : ENNReal.ofReal ((B.card : ℝ) * (2⁻¹ : ℝ) ^ Module.finrank ℝ W) ≤
        ENNReal.ofReal 1 := by
      simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_one] using h2
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h3
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℝ W := by positivity
  have hcast : (B.card : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℝ W := by
    rw [inv_pow] at hreal
    have := mul_le_mul_of_nonneg_right hreal hpow_pos.le
    field_simp [hpow_pos.ne'] at this
    linarith
  exact_mod_cast hcast

/-- **Danzer–Grünbaum bound**: any finite set of points in `ℝ^d` in which all triples satisfy
`0 ≤ ⟪y - x, z - x⟫` (no obtuse angles) has cardinality at most `2 ^ d`. -/
theorem card_le_two_pow_of_nonneg_inner {d : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hnonneg : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪y - x, z - x⟫) :
    A.card ≤ 2 ^ d := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun a ↦ a - a₀) '' (A : Set (EuclideanSpace ℝ (Fin d))))
  have hmemW : ∀ a ∈ A, a - a₀ ∈ W := fun a ha ↦
    Submodule.subset_span ⟨a, ha, rfl⟩
  let B : Finset W := A.attach.image fun a ↦ ⟨a.1 - a₀, hmemW a.1 a.2⟩
  have hBcard : B.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hxy))
  have h0B : (0 : W) ∈ B := by
    refine Finset.mem_image.mpr ⟨⟨a₀, ha₀⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext (sub_self a₀)
  have hspanB : Submodule.span ℝ (B : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rcases w with ⟨x, hx⟩
    have hmem : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ W),
        (⟨x, hx⟩ : W) ∈ Submodule.span ℝ (B : Set W) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨a, ha, rfl⟩
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))
      | zero => exact Submodule.zero_mem _
      | add y z hy hz ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul r y hy ihy => exact Submodule.smul_mem _ r ihy
    exact hmem x hx
  have hBnonneg : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, 0 ≤ ⟪y - x, z - x⟫ := by
    intro x hx y hy z hz
    rcases Finset.mem_image.mp hx with ⟨⟨ax, hax⟩, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨⟨ay, hay⟩, _, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨⟨az, haz⟩, _, rfl⟩
    have hsub1 : (ay - a₀) - (ax - a₀) = ay - ax := by abel
    have hsub2 : (az - a₀) - (ax - a₀) = az - ax := by abel
    change 0 ≤ ⟪(ay - a₀) - (ax - a₀), (az - a₀) - (ax - a₀)⟫
    rw [hsub1, hsub2]
    exact hnonneg ax hax ay hay az haz
  have hleW : B.card ≤ 2 ^ Module.finrank ℝ W :=
    card_le_two_pow_of_nonneg_inner_span_top h0B hspanB hBnonneg
  have hdim : Module.finrank ℝ W ≤ d := by
    have h1 := Submodule.finrank_le W
    simpa [finrank_euclideanSpace_fin] using h1
  rw [← hBcard]
  exact hleW.trans (Nat.pow_le_pow_right (by norm_num) hdim)

/-- **Danzer–Grünbaum theorem (Erdős Problem 224)**: any `2^d + 1` points in `ℝ^d` contain three
distinct points determining an obtuse angle (`∠ y x z > π / 2`).

Source: L. Danzer and B. Grünbaum, *Über zwei Probleme bezüglich konvexer Körper von P. Erdős
und von V. L. Klee*, Math. Z. 79 (1962), 95–99. -/
theorem obtuseAngle_of_card_eq_two_pow_add_one (d : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : A.card = 2 ^ d + 1) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Real.pi / 2 < EuclideanGeometry.angle y x z := by
  by_contra hno
  push Not at hno
  have hnonneg : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪y - x, z - x⟫ :=
    nonneg_inner_of_not_obtuse fun x hx y hy z hz hxy hxz hyz ↦
      not_lt.mpr (hno x hx y hy z hz hxy hxz hyz)
  have hle : A.card ≤ 2 ^ d := card_le_two_pow_of_nonneg_inner hnonneg
  omega

end MathlibExt.Geometry.DanzerGrunbaum
