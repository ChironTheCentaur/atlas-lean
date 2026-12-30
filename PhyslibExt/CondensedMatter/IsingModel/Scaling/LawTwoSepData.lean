/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepRep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProd

/-!
# The Edge Vectors of the Two-Block Identity in Terms of Tests

Rung TS3 of the two-block identity `TwoSepIdentity` (Z. Qiu, *Universal rotational invariance of
three-dimensional spin models*, arXiv:2612.26587, `angle.tex`, `sec:two`). `LawTwoSepRep` proves
the pairing representation for edge vectors given as `EdgeTests`; `LawTwoSepEdge` produces the edge
vectors `χ(A) [b_n · (u(A) ∘ τ)]` from an `EdgeData`. This file joins the two for slab blocks
`B_n = X(re n) + i X(im n)`:

* `exists_monoApprox_smearedProd_pos`: the family monomials approximating a product of smeared
  fields with tests in the positive half can be taken in the positive half;
* `ins_posApprox`: inserting a coordinate `X(f_r)` in front of a shifted variable `u ∘ τ` puts the
  test `f_r` in front of the shifted tests `G(· - v)` of `u`;
* `EdgeTests.ofEdgeData`: **the edge vectors of an `EdgeData` over slab blocks are `EdgeTests`**,
  with outer tests `G A (· - v)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.RealAxisPairing
open scoped ENNReal

variable {d : ℕ}

/-! ## Approximating monomials in the positive half -/

/-- **The product of smeared fields is approximated by family monomials of the positive half**
(`exists_monoApprox_smearedProd`, keeping the support of the approximating tests). -/
theorem exists_monoApprox_smearedProd_pos [MomentScales d]
    {T : TestFamily d} {hd : 2 < d} {Rs : SiteReflection d}
    {ρ : RealReflection Rs} (hT : IsSuppDense T ρ) {k : ℕ} {A : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i)
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ i, Continuous (g i))
    (hs : ∀ i z, g i z ≠ 0 → 0 ≤ ρ.L z) (hsupp : ∀ i, SupportedIn (A i : ℝ) (g i)) {M : ℝ}
    (hM : ∀ i z, |g i z| ≤ M) :
    ∃ a : MonoApprox T hd id (smearedProdL4 hT hA hg hs hsupp) g A,
      a.Mb = M + 1 ∧ ∀ n i, a.j n i ∈ posIdx T ρ := by
  have hch : ∀ i n, ∃ j, T.A j = A i ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) ∧
      SupportedIn (A i : ℝ) (T.f j) ∧ ∀ z, |T.f j z - g i z| ≤ (1 / 2 : ℝ) ^ n := fun i n =>
    hT (A i) (hA i) (g i) (hg i) (hs i) (hsupp i) _ (by positivity)
  choose j hjA hjs hjsupp hjε using hch
  set J : ℕ → Fin k → ℕ := fun n i => j i n
  have hconv : AllLpConv (isingLaw T hd : Measure (ℕ → ℝ)) (fun n x => ∏ i, x (J n i))
      (smearedProd hT hA hg hs hsupp) :=
    allLpConv_prod (fun i => allLp_smeared hT (hA i) (hg i) (hs i) (hsupp i))
      (fun n i => allLp_eval T hd (J n i))
      (fun i => allLpConv_smeared hT (hA i) (hg i) (hs i) (hsupp i) (hjA i) (fun n => by positivity)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun n z _ => hjε i n z))
  refine ⟨{
    j := J
    v := fun n => (memLp_monoFun_four T hd (J n)).toLp _
    hv := fun n => MemLp.coeFn_toLp _
    lim := ?_
    supp_own := fun n i => by simp only [id, J, hjA i n]; exact hjsupp i n
    supp_R := fun n i => hjsupp i n
    Mb := M + 1
    bound := fun n i z => ?_
    unif := fun ε hε => ?_ }, rfl, fun n i => hjs i n⟩
  · rw [smearedProdL4, Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    refine (hconv 4 (by norm_num)).congr fun n => ?_
    refine eLpNorm_congr_norm_ae
      (((allLp_prod fun i => allLp_eval T hd (J n i)).aestronglyMeasurable).sub
        (allLp_smearedProd hT hA hg hs hsupp).aestronglyMeasurable)
      ((memLp_monoFun_four T hd (J n)).aestronglyMeasurable.sub
        ((allLp_smearedProd hT hA hg hs hsupp 4).ofReal (K := ℂ)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, monoFun, smearedProd]
    erw [← Complex.ofReal_sub, Complex.norm_real]
    simp
  · have h1 := (hjε i n z).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h2 := abs_sub_abs_le_abs_sub (T.f (j i n) z) (g i z)
    simp only [id, J]
    linarith [hM i z]
  · obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).eventually (gt_mem_nhds hε) |>.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop N] with n hn i z
    simp only [id, J]
    exact (hjε i n z).trans (hN n hn).le

/-! ## Inserting a coordinate in front of a shifted variable -/

section Insert

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}

variable (T) in
/-- The coordinate `x ↦ x_r` in `L⁴` of the law. -/
noncomputable def coordL4 [MomentScales d]
    (r : ℕ) : Lp ℂ 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) :=
  (memLp_monoFun_four T hd'.out (fun _ : Fin 1 => r)).toLp _

theorem coeFn_coordL4 [MomentScales d] (r : ℕ) :
    (coordL4 T r : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun x => (x r : ℂ) := by
  filter_upwards [(memLp_monoFun_four T hd'.out (fun _ : Fin 1 => r)).coeFn_toLp] with x hx
  rw [coordL4, hx]; simp [monoFun]

/-- **A coordinate in front of a shifted variable**: if `u` is approximated in `L⁴` by family
monomials of the positive half with tests `G`, then `x_r · (u ∘ τ)`, `τ` the index map of the
translation by `v`, is approximated in `L²` by family monomials of the positive half with tests
`f_r`, `G(· - v)`; in particular it lies in the half space. -/
theorem ins_posApprox [MomentScales d] (hsT : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) {r : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : T.f r = g)
    (hr : r ∈ posIdx T c.real) {σ : ℕ → ℕ}
    (hσP : ∀ j ∈ posIdx T c.real, σ j ∈ posIdx T c.real)
    (hσ : MeasurePreserving (lawRefl σ) (isingLaw T hd'.out : Measure (ℕ → ℝ))
      (isingLaw T hd'.out)) {v : Fin d → ℝ} (hσf : ∀ j z, T.f (σ j) z = T.f j (z - v)) {k : ℕ}
    {u : Lp ℂ 4 (isingLaw T hd'.out : Measure (ℕ → ℝ))} {G : Fin k → (Fin d → ℝ) → ℝ}
    {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i) (a : MonoApprox T hd'.out id u G R)
    (ha : ∀ n i, a.j n i ∈ posIdx T c.real) :
    ∃ h : ins4 (coordL4 T r) (lawRefl σ) hσ u ∈ halfV (T := T) (posIdx T c.real) hd'.out,
      PosApprox (c := c) ⟨_, h⟩ (Fin.append (fun _ : Fin 1 => g) fun i z => G i (z - v)) := by
  subst hg
  set J : ℕ → Fin (1 + k) → ℕ := fun n => Fin.append (fun _ => r) fun i => σ (a.j n i) with hJ
  have hJp : ∀ n i, J n i ∈ posIdx T c.real := fun n i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [hJ] using hr
    · simpa [hJ] using hσP _ (ha n i)
  have hv : ∀ n, (ins4 (coordL4 T r) (lawRefl σ) hσ (a.v n) : (ℕ → ℝ) → ℂ)
      =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))] monoFun (J n) := fun n => by
    filter_upwards [coeFn_ins4 (coordL4 T r) (lawRefl σ) hσ (a.v n), coeFn_coordL4 (T := T) r,
      hσ.quasiMeasurePreserving.ae_eq_comp (a.hv n)] with x h1 h2 h3
    rw [h1, h2]
    simp only [Function.comp_apply] at h3
    rw [h3]
    simp [monoFun, hJ, Fin.prod_univ_add, lawRefl]
  have hlim : Tendsto (fun n => ins4 (coordL4 T r) (lawRefl σ) hσ (a.v n)) atTop
      (𝓝 (ins4 (coordL4 T r) (lawRefl σ) hσ u)) :=
    ((ins4 (coordL4 T r) (lawRefl σ) hσ).continuous.tendsto u).comp a.lim
  have hmem : ins4 (coordL4 T r) (lawRefl σ) hσ u ∈ halfV (T := T) (posIdx T c.real) hd'.out := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      (Eventually.of_forall fun n => ?_)
    have h : ins4 (coordL4 T r) (lawRefl σ) hσ (a.v n) =
        (memLp_monoFun (T := T) hd'.out (J n)).toLp _ :=
      Lp.ext ((hv n).trans (memLp_monoFun hd'.out (J n)).coeFn_toLp.symm)
    rw [h]
    exact monoFun_mem_halfV (J n) (hJp n)
  set b : ℕ := ⌈‖v‖⌉₊
  have hb : ‖v‖ ≤ b := Nat.le_ceil _
  refine ⟨hmem, Fin.append (fun _ => T.A r) (fun i => R i + b), fun i => ?_, ⟨J, _, hv, hlim,
    fun n i => hsT _, fun n i => ?_, max (T.bdd r).choose a.Mb, fun n i z => ?_,
    fun ε hε => ?_⟩, hJp⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using T.one_le r
    · have := hR i; simp only [Fin.append_right]; omega
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [hJ] using hsT r
    · simp only [hJ, id, Fin.append_right, Nat.cast_add]
      rw [funext (hσf _)]
      exact supportedIn_sub (a.supp_R n i) hb
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hJ, id, Fin.append_left]
      exact ((T.bdd r).choose_spec z).trans (le_max_left _ _)
    · simp only [hJ, id, Fin.append_right, hσf]
      exact (a.bound n i _).trans (le_max_right _ _)
  · filter_upwards [a.unif ε hε] with n hn i z
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [hJ] using hε.le
    · simp only [hJ, id, Fin.append_right, hσf]
      exact hn i _

end Insert

/-- The insertion is linear in the inserted variable. -/
theorem ins4_add_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p q : Lp ℂ 4 μ) (a : ℂ)
    (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) (f : Lp ℂ 4 μ) :
    ins4 (p + a • q) τ hτ f = ins4 p τ hτ f + a • ins4 q τ hτ f := by
  simp only [ins4, map_add, map_smul, ContinuousLinearMap.comp_apply, add_apply, smul_apply]

/-! ## The edge vectors of an `EdgeData` over slab blocks -/

section Slab

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] {base : B → SuppBase d}
  {c : ChartMirror d} (D : SlabBlockData base c)

omit hd' in
/-- The index shift of the slab blocks translates the tests by `v`. -/
theorem f_σB (j : ℕ) (z : Fin d → ℝ) :
    (suppFamily (sumBase base)).f (D.σB j) z =
      (suppFamily (sumBase base)).f j (z - realVec D.v) := by
  rw [SlabBlockData.σB, suppFamily_f_σ]
  simp only
  rw [← Subgroup.coe_inv, trG_inv_apply]

variable [MomentScales d]

variable {χ : ℝ × ℝ → ℝ} {x : ℝ}
  {Wf : ℝ × ℝ → ℂ → RS (lawRefl (suppRefl (sumBase base) c).θ)
    (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
    (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real) hd'.out)}

/-- The coordinates of the real and imaginary parts of the block. -/
noncomputable def blkIdx (s : Bool) (n : ℤ × ℤ) : ℕ := if s then D.rIdx n else D.sIdx n

/-- The tests of the real and imaginary parts of the block. -/
noncomputable def blkTest (s : Bool) (n : ℤ × ℤ) : (Fin d → ℝ) → ℝ :=
  (base (if s then D.re n else D.im n)).f

omit hd' [MomentScales d] in
theorem blkIdx_mem (s : Bool) (n : ℤ × ℤ) :
    blkIdx D s n ∈ posIdx (suppFamily (sumBase base)) c.real := by
  cases s
  · exact D.sIdx_mem n
  · exact D.rIdx_mem n

omit hd' [MomentScales d] in
theorem f_blkIdx (s : Bool) (n : ℤ × ℤ) :
    (suppFamily (sumBase base)).f (blkIdx D s n) = blkTest D s n := by
  cases s
  · exact SlabBlockData.idx_f _
  · exact SlabBlockData.idx_f _

/-- The `L⁴` class of the block is `X(re n) + i X(im n)`. -/
theorem EdgeData.b_eq (H : EdgeData D.toTruncBlocks χ Wf x) (n : ℤ × ℤ) :
    H.b n = coordL4 _ (blkIdx D true n) + Complex.I • coordL4 _ (blkIdx D false n) := by
  refine Lp.ext ?_
  filter_upwards [H.hb n, Lp.coeFn_add (coordL4 (suppFamily (sumBase base)) (blkIdx D true n))
      (Complex.I • coordL4 _ (blkIdx D false n)),
    Lp.coeFn_smul Complex.I (coordL4 (suppFamily (sumBase base)) (blkIdx D false n)),
    coeFn_coordL4 (T := suppFamily (sumBase base)) (blkIdx D true n),
    coeFn_coordL4 (T := suppFamily (sumBase base)) (blkIdx D false n)] with ω h1 h2 h3 h4 h5
  rw [← h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
  rfl

/-- The edge vector as a combination of the real and imaginary parts of the block. -/
theorem EdgeData.coe_g (H : EdgeData D.toTruncBlocks χ Wf x) (n : ℤ × ℤ) (A : ℝ × ℝ) :
    (H.g n A : Lp ℂ 2 (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ))) =
      (χ A : ℂ) • (ins4 (coordL4 _ (blkIdx D true n)) (lawRefl D.σB)
          (measurePreserving_suppσ hd'.out (sumBase base) (trG D.v)) (H.u A) +
        Complex.I • ins4 (coordL4 _ (blkIdx D false n)) (lawRefl D.σB)
          (measurePreserving_suppσ hd'.out (sumBase base) (trG D.v)) (H.u A)) := by
  have h := measurePreserving_suppσ hd'.out (sumBase base) (trG D.v)
  change ins4 (H.b n) (lawRefl D.σB) h ((χ A : ℂ) • H.u A) = _
  rw [H.b_eq D n, map_smul]
  exact congrArg _ (ins4_add_smul _ _ _ _ h _)

/-- **The edge vectors of an `EdgeData` over slab blocks are `EdgeTests`**: the moved outer
variable `u A` has tests `G A` (monomials of the positive half), the block test is
`amp (pos z) φ z e^{iπ n·pos z/2}`; the outer tests of the edge vector are `G A (· - v)`, moved
past the slab. -/
noncomputable def EdgeTests.ofEdgeData (H : EdgeData D.toTruncBlocks χ Wf x) {k : ℕ}
    {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hu : ∀ A, χ A ≠ 0 → ∃ a : MonoApprox (suppFamily (sumBase base)) hd'.out id (H.u A) (G A) R,
      ∀ n i, a.j n i ∈ posIdx (suppFamily (sumBase base)) c.real)
    (Q : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) (amp : (Fin 2 → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hphase : ∀ n z, (blkTest D true n z : ℂ) + Complex.I * (blkTest D false n z : ℂ) =
      ((amp (Q.pos z) * φ z : ℝ) : ℂ) * offsetChar n (RealAxisPairing.toPair (Q.pos z))) :
    EdgeTests (T := suppFamily (sumBase base)) (c := c) χ H.g k :=
  have key := fun s n A (hA : χ A ≠ 0) => ins_posApprox (c := c)
    (suppFamily_supportedIn (sumBase base)) (f_blkIdx D s n) (blkIdx_mem D s n)
    (fun _ hj => D.σB_mem hj)
    (measurePreserving_suppσ hd'.out (sumBase base) (trG D.v)) (f_σB D) hR
    (hu A hA).choose (hu A hA).choose_spec
  open Classical in
  { f := fun s n A => if hA : χ A ≠ 0 then ⟨_, (key s n A hA).choose⟩ else 0
    Gb := blkTest D
    G := fun A i z => G A i (z - realVec D.v)
    g_zero := fun n A hA => by
      refine Subtype.ext ?_
      rw [H.coe_g D n A, hA, Complex.ofReal_zero, zero_smul]; rfl
    g_eq := fun n A hA => by
      rw [dite_eq_left hA, dite_eq_left hA]
      exact Subtype.ext (H.coe_g D n A)
    approx := fun s n A hA => by
      rw [dite_eq_left hA]
      exact (key s n A hA).choose_spec
    Q := Q
    amp := amp
    φ := φ
    phase := hphase }

end Slab

end StatMech.Ising.Scaling.Law.TwoSep
