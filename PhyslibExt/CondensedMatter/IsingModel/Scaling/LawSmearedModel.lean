/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModelBox
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetRep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetTests
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSuppModelReal

/-!
# Model vectors are products of smeared fields

Rung R4 of the `L⁴` strip vectors of the 3D Ising limit (Z. Qiu, *Universal rotational invariance
of three-dimensional spin models*, arXiv:2612.26587, `reflection.tex`, `sec:rp`, and `angle.tex`,
`lem:cost`): the repaired model-vector map `toLawSuppₗᵢ` / `chartToLawEₗᵢ` (#1212) sends the vector
of a supported monomial `∏ Φ(g_i)` to the class of the **product of smeared fields**
`∏ X(g_i)` (`LawL4.smearedProdL4`, #1207), whatever box radii are used on either side.

* `exists_famSeq`: approximating family indices with the boxes of `p`, positive-half and
  box support, `|f_{J n i} - g_i| ≤ 2^{-n}` on all of `ℝ^d` (`IsSuppDense`);
* `tendsto_isingVec_famSeq`: their monomials converge to `[p]` in `isingOS`
  (`norm_isingVec_sub_sq_le`);
* `tendsto_monoL2_famSeq`: their `L²` classes converge to `∏ X(g_i)` (`allLpConv_prod` at
  exponent `2`);
* `mem_halfV_smearedProdL4`: hence `∏ X(g_i)` is a **half-space variable** (`halfV` is closed and
  contains the family monomials of positive-half indices);
* `toLawSuppₗᵢ_eq_smeared`, `toLawSuppₗᵢ_eq_smeared_boxes`: **`toLawSuppₗᵢ [p] = [∏ X(g_i)]`**
  (the boxes of the smeared fields may differ from those of `p`: `isingVec_withBoxes`);
* `chartToLawEₗᵢ_hvec_smeared`: the same for chart monomials `CMono.of g h` (any supporting
  boxes);
* `offW F hT hG hB A`: **the model offset vector**, the chart vector of the clamped offset tests
  `z ↦ G0 i (z + φ(clamp A))` of `LawOffsetTests` mapped into `lawE F`; `offW_eq`:
  `offW A = [incl42 (offU A)]` for **every** offset `A ∈ ℝ²` (the clamp makes the tests admissible
  everywhere), so `offW` meets the `hW` of `LawL4.exists_rep_offsetCoeff` with `u = offU`;
  `offW_eq_translate`: on the box `|A₁|, |A₂| ≤ 3/2` it is the class of the unclamped product in
  the `IsOffsetTranslate` form;
* `isSuppDense_qiuTower`, `offW_qiuTower_eq`: the same over the common base of all heights,
  `suppFamily (sumBase (qiuTowerBase suppPolyBase P E))` with `suppRefl`, the form `eq_one_qiuAt`
  takes (no hypothesis left but the box condition `OffsetBox` on the base tests).

No derivatives enter. Credit: Z. Qiu (the identification of the reflection space of the moment
limit with the half-space variables of the limit law).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing
open scoped ENNReal ContDiff

variable {d : ℕ} {T : TestFamily d} [hd : Fact (2 < d)] {c : ChartMirror d}

/-! ## An approximating sequence of family monomials -/

omit hd in
/-- **Approximating family indices** for a supported monomial: the boxes of `p`, positive-half and
box support, and `|f_{J n i} - g_i| ≤ 2^{-n}` everywhere. -/
theorem exists_famSeq (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real) (hp : p.IsSupp) :
    ∃ J : ℕ → Fin p.k → ℕ, (∀ n i, T.A (J n i) = p.A i) ∧
      (∀ n i z, T.f (J n i) z ≠ 0 → 0 ≤ c.real.L z) ∧
      (∀ n i, SupportedIn (p.A i : ℝ) (T.f (J n i))) ∧
      ∀ n i z, |T.f (J n i) z - p.f i z| ≤ (1 / 2 : ℝ) ^ n := by
  have hch : ∀ i n, ∃ j, T.A j = p.A i ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ c.real.L z) ∧
      SupportedIn (p.A i : ℝ) (T.f j) ∧ ∀ z, |T.f j z - p.f i z| ≤ (1 / 2 : ℝ) ^ n :=
    fun i n => hT (p.A i) (p.one_le i) (p.f i) (p.cont i) (p.supp i) (hp i) _ (by positivity)
  choose j hjA hjs hjsupp hjε using hch
  exact ⟨fun n i => j i n, fun n i => hjA i n, fun n i => hjs i n, fun n i => hjsupp i n,
    fun n i => hjε i n⟩

omit hd in
/-- The family monomials of an approximating sequence are supported. -/
theorem famSeq_isSupp {p : PosMono c.real} {J : ℕ → Fin p.k → ℕ}
    (hJA : ∀ n i, T.A (J n i) = p.A i) (hJs : ∀ n i z, T.f (J n i) z ≠ 0 → 0 ≤ c.real.L z)
    (hJsupp : ∀ n i, SupportedIn (p.A i : ℝ) (T.f (J n i))) (n : ℕ) :
    (⟨p.k, J n, hJs n⟩ : FamMono T c.real).toPos.IsSupp := fun i => by
  change SupportedIn (T.A (J n i) : ℝ) (T.f (J n i))
  rw [hJA n i]
  exact hJsupp n i

/-! ## The model side -/

/-- **The approximating monomials converge to `[p]` in `isingOS`.** -/
theorem tendsto_isingVec_famSeq [MomentScales d] (p : PosMono c.real) {J : ℕ → Fin p.k → ℕ}
    (hJA : ∀ n i, T.A (J n i) = p.A i) (hJs : ∀ n i z, T.f (J n i) z ≠ 0 → 0 ≤ c.real.L z)
    (hJε : ∀ n i z, |T.f (J n i) z - p.f i z| ≤ (1 / 2 : ℝ) ^ n) :
    Tendsto (fun n => isingVec c (⟨p.k, J n, hJs n⟩ : FamMono T c.real).toPos) atTop
      (𝓝 (isingVec c p)) := by
  have hB : ∀ i, ∃ B, ∀ z ∈ cube d (p.A i), |p.f i z| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_cube (p.A i)).exists_bound_of_continuousOn
      (p.cont i).continuousOn
    exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
  choose B hB using hB
  set Bm : ℝ := ∑ i, |B i| with hBm
  have hBm' : ∀ i, ∀ z ∈ cube d (p.A i), |p.f i z| ≤ Bm := fun i z hz =>
    (hB i z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  set Lc := momentLipConst d (p.k + p.k) (Fin.append p.A p.A) (Bm + 1)
  have hsq : ∀ n, ‖isingVec c (⟨p.k, J n, hJs n⟩ : FamMono T c.real).toPos - isingVec c p‖ ^ 2 ≤
      2 * (Lc * (1 / 2 : ℝ) ^ n) := fun n => by
    rw [FamMono.toPos_eq p (J n) (hJA n) (hJs n), norm_sub_rev]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine norm_isingVec_sub_sq_le c p (fun i => T.f (J n i)) (fun _ => T.cont _) (hJs n)
      (by positivity) (Mb := Bm + 1) (fun i z hz => (hBm' i z hz).trans (by linarith))
      (fun i z hz => ?_) (fun i z _ => by rw [abs_sub_comm]; exact hJε n i z)
    have h1 := hJε n i z
    have h2 := hBm' i z hz
    have : |T.f (J n i) z| ≤ |T.f (J n i) z - p.f i z| + |p.f i z| := by
      simpa using abs_add_le (T.f (J n i) z - p.f i z) (p.f i z)
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (2 * (Lc * (1 / 2 : ℝ) ^ n))) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    have := ((Real.continuous_sqrt.tendsto _).comp ((h0.const_mul Lc).const_mul 2))
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have := Real.abs_le_sqrt (hsq n)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-! ## The law side -/

/-- **The approximating monomials converge in `L²` to the product of smeared fields.** -/
theorem tendsto_monoL2_famSeq [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp) {J : ℕ → Fin p.k → ℕ}
    (hJA : ∀ n i, T.A (J n i) = p.A i) (hJs : ∀ n i z, T.f (J n i) z ≠ 0 → 0 ≤ c.real.L z)
    (hJε : ∀ n i z, |T.f (J n i) z - p.f i z| ≤ (1 / 2 : ℝ) ^ n) :
    Tendsto (fun n => monoL2 hd.out (⟨p.k, J n, hJs n⟩ : FamMono T c.real)) atTop
      (𝓝 (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
        (fun i => hp i)))) := by
  set μ : Measure (ℕ → ℝ) := (isingLaw T hd.out : Measure (ℕ → ℝ))
  have hconv : LawL4.AllLpConv μ (fun n x => ∏ i, x (J n i))
      (LawL4.smearedProd hT p.one_le p.cont p.supp (fun i => hp i)) :=
    LawL4.allLpConv_prod
      (fun i => LawL4.allLp_smeared hT (p.one_le i) (p.cont i) (p.supp i) (hp i))
      (fun n i => LawL4.allLp_eval T hd.out (J n i))
      (fun i => LawL4.allLpConv_smeared hT (p.one_le i) (p.cont i) (p.supp i) (hp i)
        (fun n => hJA n i) (fun n => by positivity)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun n z _ => hJε n i z))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (hconv 2 (by norm_num)).congr fun n => ?_
  have h1 := MemLp.coeFn_toLp (memLp_monoFun (T := T) hd.out (J n))
  have h2 := LawL4.coeFn_incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
        (fun i => hp i))
  have h3 := LawL4.coeFn_smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp hp
  refine eLpNorm_congr_norm_ae
    (((LawL4.allLp_prod fun i => LawL4.allLp_eval T hd.out (J n i)).aestronglyMeasurable).sub
      (LawL4.allLp_smearedProd hT p.one_le p.cont p.supp (fun i => hp i)).aestronglyMeasurable)
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  simp only [Pi.sub_apply]
  rw [show monoL2 hd.out (⟨p.k, J n, hJs n⟩ : FamMono T c.real) =
    (memLp_monoFun (T := T) hd.out (J n)).toLp _ from rfl, e1, e2, e3]
  simp only [monoFun, LawL4.smearedProd]
  rw [← Complex.ofReal_sub, Complex.norm_real]

/-- **The product of smeared fields is a half-space variable.** -/
theorem mem_halfV_smearedProdL4 [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp) :
    LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
        (fun i => hp i)) ∈
      halfV (T := T) (posIdx T c.real) hd.out := by
  obtain ⟨J, hJA, hJs, -, hJε⟩ := exists_famSeq hT p hp
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (tendsto_monoL2_famSeq hT p hp hJA hJs hJε)
    (Eventually.of_forall fun n => monoFun_mem_halfV (J n) fun i z hz => hJs n i z hz)

/-! ## The identification -/

variable (F : FamilyReflection T c.real)

/-- **The model vector of a supported monomial is the product of its smeared fields**:
`toLawSuppₗᵢ [∏ Φ(g_i)] = [∏ X(g_i)]` in `lawE F` (same boxes on both sides). -/
theorem toLawSuppₗᵢ_eq_smeared [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp)
    (hmem : LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
        (fun i => hp i)) ∈
      halfV (T := T) (posIdx T c.real) hd.out) :
    toLawSuppₗᵢ F hT ⟨isingVec c p, isingVec_mem_suppOS c p hp⟩ =
      ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
        (fun i => hp i)))
          hmem :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  obtain ⟨J, hJA, hJs, hJsupp, hJε⟩ := exists_famSeq hT p hp
  have hsupp := famSeq_isSupp hJA hJs hJsupp
  set a : ℕ → FamMono T c.real := fun n => ⟨p.k, J n, hJs n⟩ with ha
  -- the model side
  have hmod : Tendsto (fun n => toLawSuppₗᵢ F hT ⟨isingVec c (a n).toPos,
      isingVec_mem_suppOS c _ (hsupp n)⟩) atTop
      (𝓝 (toLawSuppₗᵢ F hT ⟨isingVec c p, isingVec_mem_suppOS c p hp⟩)) := by
    refine ((toLawSuppₗᵢ F hT).continuous.tendsto _).comp ?_
    rw [tendsto_subtype_rng]
    exact tendsto_isingVec_famSeq p hJA hJs hJε
  -- the law side
  have hlaw : Tendsto (fun n => toLawSuppₗᵢ F hT ⟨isingVec c (a n).toPos,
      isingVec_mem_suppOS c _ (hsupp n)⟩) atTop
      (𝓝 ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT p.one_le p.cont p.supp
          (fun i => hp i))) hmem :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F)) := by
    have hL2 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_monoL2_famSeq hT p hp hJA hJs hJε)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hL2
    rw [toLawSuppₗᵢ_isingVec F hT (a n) (hsupp n), ← Completion.coe_sub, Completion.norm_coe]
    refine (OSVec.norm_le _).trans (le_of_eq ?_)
    rw [OSVec.vec_sub, OSVec.vec_mk, OSVec.vec_mk]
  exact tendsto_nhds_unique hmod hlaw

/-- **The same with any supporting boxes on the law side**: the model vector of `p` is
`[∏ X(g_i)]` with the smeared fields taken in boxes `R i ⊇ supp g_i`. -/
theorem toLawSuppₗᵢ_eq_smeared_boxes [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp) {R : Fin p.k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hsR : ∀ i, SupportedIn (R i : ℝ) (p.f i))
    (hmem : LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR p.cont p.supp hsR) ∈
      halfV (T := T) (posIdx T c.real) hd.out) :
    toLawSuppₗᵢ F hT ⟨isingVec c p, isingVec_mem_suppOS c p hp⟩ =
      ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR p.cont p.supp hsR))
          hmem :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  have e : (⟨isingVec c p, isingVec_mem_suppOS c p hp⟩ : suppOS d c) =
      ⟨isingVec c (p.withBoxes R hR), isingVec_mem_suppOS c _ hsR⟩ :=
    Subtype.ext (isingVec_withBoxes c p hp R hR hsR).symm
  rw [e]
  exact toLawSuppₗᵢ_eq_smeared F hT (p.withBoxes R hR) hsR hmem

/-- **The chart vector of admissible tests is the product of their smeared fields**, with the
smeared fields in any supporting boxes `R`. This is the form of the offset vectors: the chart
vector of the tests moved to offset `A` is `[∏ X(G A i)]`. -/
theorem chartToLawEₗᵢ_hvec_smeared [MomentScales d] (hT : LawL4.IsSuppDense T c.real) {k : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (h : GoodTests c.real g) {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hsR : ∀ i, SupportedIn (R i : ℝ) (g i))
    (hmem : LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR h.cont h.supp hsR) ∈
      halfV (T := T) (posIdx T c.real) hd.out) :
    chartToLawEₗᵢ F hT (hvec (CMono.of g h)) =
      ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR h.cont h.supp hsR))
          hmem :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  rw [chartToLawEₗᵢ_hvec]
  exact toLawSuppₗᵢ_eq_smeared_boxes F hT (CMono.of g h).toPos ((CMono.of g h).isSupp_toPos c)
    (R := R) hR hsR hmem

/-- `chartToLawEₗᵢ_hvec_smeared` with the half-space membership discharged. -/
theorem chartToLawEₗᵢ_hvec_smeared' [MomentScales d] (hT : LawL4.IsSuppDense T c.real) {k : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (h : GoodTests c.real g) {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hsR : ∀ i, SupportedIn (R i : ℝ) (g i)) :
    chartToLawEₗᵢ F hT (hvec (CMono.of g h)) =
      ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR h.cont h.supp hsR))
          (mem_halfV_smearedProdL4 hT ⟨k, R, g, hR, h.cont, h.supp⟩ hsR) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) :=
  chartToLawEₗᵢ_hvec_smeared F hT h hR hsR _


/-! ## The offset vectors -/

section Offset

variable {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b : Fin d → ℝ} {R : Fin k → ℕ}

omit hd in
/-- The clamped offset tests are admissible at every offset. -/
theorem goodTests_offTest (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : LawL4.OffsetBox c.real G0 e₀ a b R) (A : ℝ × ℝ) :
    GoodTests c.real (fun i => (LawL4.offTest hG hB 0 0 i A).f) where
  cont i := (LawL4.offTest hG hB 0 0 i A).cont
  bdd := ⟨∑ i, R i, fun i => (LawL4.offTest hG hB 0 0 i A).supp.mono (by
    exact_mod_cast Finset.single_le_sum (f := fun i => R i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))⟩
  supp i := (LawL4.offTest hG hB 0 0 i A).half

/-- **The model offset vector**: the chart vector of the clamped offset tests, in `lawE F`. -/
noncomputable def offW [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : LawL4.OffsetBox c.real G0 e₀ a b R) (A : ℝ × ℝ) : lawE F :=
  chartToLawEₗᵢ F hT (hvec (CMono.of _ (goodTests_offTest hG hB A)))

/-- The moved vector `offU A` is a half-space variable, at every offset. -/
theorem mem_halfV_offU [MomentScales d] (hT : LawL4.IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : LawL4.OffsetBox c.real G0 e₀ a b R) (A : ℝ × ℝ) :
    LawL4.incl42 (LawL4.offU (hd := hd.out) hT hR hG hB A) ∈
      halfV (T := T) (posIdx T c.real) hd.out :=
  mem_halfV_smearedProdL4 hT ⟨k, R, fun i => (LawL4.offTest hG hB 0 0 i A).f, hR,
    fun i => (LawL4.offTest hG hB 0 0 i A).cont, fun i => (LawL4.offTest hG hB 0 0 i A).half⟩
    fun i => (LawL4.offTest hG hB 0 0 i A).supp

/-- **R4: the model offset vector is the class of the moved vector `offU A`, at every offset.**
This is the `hW` of `LawL4.exists_rep_offsetCoeff` (with `u = offU`, any cutoff). -/
theorem offW_eq [MomentScales d] (hT : LawL4.IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : LawL4.OffsetBox c.real G0 e₀ a b R) (A : ℝ × ℝ) :
    offW F hT hG hB A =
      ((OSVec.mk (LawL4.incl42 (LawL4.offU (hd := hd.out) hT hR hG hB A))
          (mem_halfV_offU hT hR hG hB A) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) :=
  chartToLawEₗᵢ_hvec_smeared F hT (goodTests_offTest hG hB A) hR
    (fun i => (LawL4.offTest hG hB 0 0 i A).supp) _

/-- **On the box, in the `IsOffsetTranslate` form**: for `|A₁|, |A₂| ≤ 3/2` the model offset
vector is the class of `∏ X(G A i)`, `G A i z = G0 i (z + h((2 + s A₁)e) - h(A₂ u))`. -/
theorem offW_eq_translate [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i) {h s : ℝ}
    {e u : Fin d → ℝ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ}
    (hGt : LawL4.IsOffsetTranslate G G0 h s e u) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : LawL4.OffsetBox c.real G0 ((2 * h) • e) ((h * s) • e) (-(h • u)) R) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2)
    (hc : ∀ i, Continuous (G A i)) (hs : ∀ i z, G A i z ≠ 0 → 0 ≤ c.real.L z)
    (hsupp : ∀ i, SupportedIn (R i : ℝ) (G A i))
    (hmem : LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR hc hs hsupp) ∈
      halfV (T := T) (posIdx T c.real) hd.out) :
    offW F hT hG hB A =
      ((OSVec.mk (LawL4.incl42 (LawL4.smearedProdL4 (hd := hd.out) hT hR hc hs hsupp)) hmem :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  rw [offW_eq F hT hR hG hB A]
  congr 2
  exact congrArg _ (LawL4.offU_eq_translate hT hR hGt hG hB h1 h2 hc hs hsupp)

end Offset

end StatMech.Ising.Scaling.Law

/-! ## Over the common base of all heights -/

namespace StatMech.Ising.Scaling.Law

open MeasureTheory
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.Law.Polar
open scoped ContDiff

variable {d : ℕ} [hd : Fact (2 < d)] {c : ChartMirror d}

omit hd in
/-- **Supported density of the tower family** (`qiuTowerBase suppPolyBase P E`, every height). -/
theorem isSuppDense_qiuTower (P : ℕ → QiuProfile d) (E : QiuNormal c) :
    LawL4.IsSuppDense (suppFamily (sumBase (qiuTowerBase (suppPolyBase (d := d)) P E))) c.real :=
  isSuppDense_of_contains_suppPoly c (tests_subset_qiuTower suppPolyBase P E)

/-- **R4 over the common base of all heights**: the model offset vector of the tower family
(reflection `suppRefl`, the space of `eq_one_qiuAt`) is the class of `offU A`, at every offset,
for every profile family `P` (so for every height and every angle the base tests `G0` stand for). -/
theorem offW_qiuTower_eq [MomentScales d] (P : ℕ → QiuProfile d) (E : QiuNormal c) {k : ℕ}
    {G0 : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b : Fin d → ℝ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hB : LawL4.OffsetBox c.real G0 e₀ a b R) (A : ℝ × ℝ) :
    offW (suppRefl (sumBase (qiuTowerBase suppPolyBase P E)) c) (isSuppDense_qiuTower P E) hG hB
        A =
      ((OSVec.mk (LawL4.incl42 (LawL4.offU (hd := hd.out) (isSuppDense_qiuTower P E) hR hG hB A))
          (mem_halfV_offU (isSuppDense_qiuTower P E) hR hG hB A) :
        OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase suppPolyBase P E)) c).θ)
            (measurePreserving_lawRefl hd.out
              (suppRefl (sumBase (qiuTowerBase suppPolyBase P E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase suppPolyBase P E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase suppPolyBase P E))) c.real) hd.out)) :
        lawE (suppRefl (sumBase (qiuTowerBase suppPolyBase P E)) c)) :=
  offW_eq _ _ hR hG hB A

end StatMech.Ising.Scaling.Law
