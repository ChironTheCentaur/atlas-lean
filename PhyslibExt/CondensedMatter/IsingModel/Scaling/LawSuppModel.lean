/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairingHalf
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedProd
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSFamily

/-!
# The Supported Part of the Moment OS Space Embeds in the Limit Law

Repair of the model-vector map of the 3D Ising limit (Z. Qiu, *Universal rotational invariance of
three-dimensional spin models*, arXiv:2612.26587, `reflection.tex`, `sec:rp`).

`toLawEₗᵢ` (`LawPairingHalf`) and `isingOSLawₗᵢₑ` (`ContinuumLawDense`) assume
`TestFamily.IsBoxDense`, which asks for approximation on the whole cube of targets that need not
vanish on the cube boundary; it is false for every family whose tests are supported in their boxes,
in particular for the real family `suppFamily`. Those declarations are left untouched. Here the
moment OS side is restricted to **supported** monomials, and only `LawL4.IsSuppDense` (global
uniform approximation by supported family tests) is assumed:

* `PosMono.IsSupp p`: every test of `p` is supported in the cube of its own box radius;
* `suppOS d c`: the closed span in `isingOS d c` of the supported monomials (a Hilbert space);
* `exists_famMono_near_supp`, `isingVec_mem_range_of_supp`, `suppOS_le_range`: for a
  supported-dense family every supported monomial is a limit of family monomials, so `suppOS` lies
  in the family part (the range of `toIsingOSₗᵢ`);
* `toLawSuppₗᵢ F hT : suppOS d c →ₗᵢ[ℂ] lawE F`, the **repaired map**, with
  `toLawSuppₗᵢ_isingVec` (`[a] ↦ [∏ X(f (j i))]` on supported family monomials, the analogue of
  `toLawEₗᵢ_isingVec`) and `inner_toLawSuppₗᵢ_isingVec` (the moment inner products);
* `cToIsingOSₗᵢ`: the compact-support OS space `KernelHilbert (cKernel (isingMoment) c.real)` of the
  chart vectors (`towerVec`, `rotTower`, #1127/#1165) maps isometrically into `isingOS d c`, with
  image in `suppOS d c` (`cToIsingOSₗᵢ_mem_suppOS`: a `CMono` is supported in its canonical box);
* `chartToLawEₗᵢ F hT`: hence **every chart vector has an image in `lawE F`**
  (`chartToLawEₗᵢ_towerVec`), with the inner products of the chart space (`inner_chartToLawEₗᵢ`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology UniformSpace
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ} {Rs : SiteReflection d}

/-- **A supported monomial**: every test is supported in the cube of its own box radius. -/
def _root_.StatMech.Ising.Scaling.Transfer.PosMono.IsSupp {ρ : RealReflection Rs}
    (p : PosMono ρ) : Prop :=
  ∀ i, SupportedIn (p.A i : ℝ) (p.f i)

/-! ## The supported part of `isingOS` -/

section Supp

variable [hd : Fact (2 < d)]

variable (d) in
/-- **The supported part of the moment OS space**: the closed span of the supported monomials. -/
noncomputable def suppOS [MomentScales d] (c : ChartMirror d) : Submodule ℂ (isingOS d c) :=
  (Submodule.span ℂ {x | ∃ p : PosMono c.real, p.IsSupp ∧ x = isingVec c p}).topologicalClosure

theorem isClosed_suppOS [MomentScales d]
    (c : ChartMirror d) : IsClosed (suppOS d c : Set (isingOS d c)) :=
  Submodule.isClosed_topologicalClosure _

instance [MomentScales d] (c : ChartMirror d) : CompleteSpace (suppOS d c) :=
  (isClosed_suppOS c).completeSpace_coe

theorem isingVec_mem_suppOS [MomentScales d]
    (c : ChartMirror d) (p : PosMono c.real) (hp : p.IsSupp) :
    isingVec c p ∈ suppOS d c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, hp, rfl⟩)

end Supp

/-! ## Supported monomials are limits of family monomials -/

section Dense

variable {T : TestFamily d} [hd : Fact (2 < d)] {c : ChartMirror d}

/-- **Every supported monomial of `isingOS` is a limit of family monomials** (supported-dense
family). The proof is that of `exists_famMono_near`, with the cube approximation of `IsBoxDense`
replaced by the global approximation of `IsSuppDense`, which is asked only for supported targets. -/
theorem exists_famMono_near_supp [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp) {η : ℝ} (hη : 0 < η) :
    ∃ a : FamMono T c.real, ‖isingVec c p - isingVec c a.toPos‖ < η := by
  -- a bound of the tests of `p` on their cubes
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
  set ε : ℝ := min 1 (η ^ 2 / (2 * (2 * |Lc| + 1))) with hε
  have hden : 0 < 2 * |Lc| + 1 := by positivity
  have hεpos : 0 < ε := lt_min one_pos (div_pos (pow_pos hη 2) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ η ^ 2 / (2 * (2 * |Lc| + 1)) := min_le_right _ _
  have hj : ∀ i, ∃ j, T.A j = p.A i ∧ (∀ z, T.f j z ≠ 0 → 0 ≤ c.real.L z) ∧
      ∀ z ∈ cube d (p.A i), |T.f j z - p.f i z| ≤ ε / 2 := fun i => by
    obtain ⟨j, hjA, hjs, -, hjc⟩ :=
      hT (p.A i) (p.one_le i) (p.f i) (p.cont i) (p.supp i) (hp i) (ε / 2) (half_pos hεpos)
    exact ⟨j, hjA, hjs, fun z _ => hjc z⟩
  choose j hjA hjs hjc using hj
  refine ⟨⟨p.k, j, hjs⟩, ?_⟩
  rw [FamMono.toPos_eq p j hjA hjs]
  have hgM : ∀ i, ∀ z ∈ cube d (p.A i), |T.f (j i) z| ≤ Bm + 1 := fun i z hz => by
    have h1 := hjc i z hz
    have h2 := hBm' i z hz
    have : |T.f (j i) z| ≤ |T.f (j i) z - p.f i z| + |p.f i z| := by
      simpa using abs_add_le (T.f (j i) z - p.f i z) (p.f i z)
    linarith
  have hsq := norm_isingVec_sub_sq_le c p (fun i => T.f (j i)) (fun _ => T.cont _) hjs
    hεpos (Mb := Bm + 1) (fun i z hz => (hBm' i z hz).trans (by linarith))
    hgM (fun i z hz => by
      rw [abs_sub_comm]; exact (hjc i z hz).trans (by linarith))
  have hLe : 2 * (Lc * ε) ≤ (2 * |Lc| + 1) * ε := by
    nlinarith [le_abs_self Lc, abs_nonneg Lc]
  have hlt : (2 * |Lc| + 1) * ε < η ^ 2 := by
    have h1 : (2 * |Lc| + 1) * ε ≤ (2 * |Lc| + 1) * (η ^ 2 / (2 * (2 * |Lc| + 1))) :=
      mul_le_mul_of_nonneg_left hε2 hden.le
    have h2 : (2 * |Lc| + 1) * (η ^ 2 / (2 * (2 * |Lc| + 1))) = η ^ 2 / 2 := by
      field_simp
    have h3 : 0 < η ^ 2 := pow_pos hη 2
    linarith
  have hsq' : ‖isingVec c p - isingVec c (p.withTests (fun i => T.f (j i))
      (fun _ => T.cont _) hjs)‖ ^ 2 < η ^ 2 := lt_of_le_of_lt (hsq.trans hLe) hlt
  exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq'

theorem isingVec_mem_range_of_supp [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p : PosMono c.real)
    (hp : p.IsSupp) : isingVec c p ∈ Set.range (toIsingOSₗᵢ T c) := by
  rw [← (isClosed_range_toIsingOSₗᵢ T c).closure_eq, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨a, ha⟩ := exists_famMono_near_supp hT p hp hη
  exact ⟨_, ⟨hvec a, toIsingOSₗᵢ_hvec a⟩, by rwa [dist_eq_norm]⟩

/-- **The supported part of `isingOS` lies in the family part** (supported-dense family). -/
theorem suppOS_le_range [MomentScales d] (hT : LawL4.IsSuppDense T c.real) :
    suppOS d c ≤ LinearMap.range (toIsingOSₗᵢ T c).toLinearMap := by
  have hcl : IsClosed ((LinearMap.range (toIsingOSₗᵢ T c).toLinearMap :
      Submodule ℂ (isingOS d c)) : Set (isingOS d c)) := by
    rw [LinearMap.coe_range]
    exact isClosed_range_toIsingOSₗᵢ T c
  refine Submodule.topologicalClosure_minimal _ ?_ hcl
  rw [Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨y, hy⟩ := isingVec_mem_range_of_supp hT p hp
  exact LinearMap.mem_range.2 ⟨y, hy⟩

/-! ## The repaired map into the law's half-space reflection space -/

variable (F : FamilyReflection T c.real)

/-- The inclusion of `suppOS` into the family part, as a linear isometry. -/
noncomputable def suppInclₗᵢ [MomentScales d] (hT : LawL4.IsSuppDense T c.real) :
    suppOS d c →ₗᵢ[ℂ] LinearMap.range (toIsingOSₗᵢ T c).toLinearMap where
  toLinearMap := Submodule.inclusion (suppOS_le_range hT)
  norm_map' _ := rfl

/-- **The supported part of the moment OS space embeds isometrically into the law's half-space
reflection space** (supported-dense family with a reflection `F`): back along the family part,
then `toLawOSₗᵢ`, then the inclusion `inclₗᵢ`. -/
noncomputable def toLawSuppₗᵢ [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) : suppOS d c →ₗᵢ[ℂ] lawE F :=
  (inclₗᵢ F).comp ((toLawOSₗᵢ F).comp
    ((toIsingOSₗᵢ T c).equivRange.symm.toLinearIsometry.comp (suppInclₗᵢ hT)))

/-- The map on a vector with a known family-part preimage. -/
theorem toLawSuppₗᵢ_eq [MomentScales d] (hT : LawL4.IsSuppDense T c.real) (x : suppOS d c)
    (y : KernelHilbert (famKernel T c.real hd.out)) (hy : toIsingOSₗᵢ T c y = x) :
    toLawSuppₗᵢ F hT x = inclₗᵢ F (toLawOSₗᵢ F y) := by
  have h : (toIsingOSₗᵢ T c).equivRange.symm (suppInclₗᵢ hT x) = y := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact Subtype.ext hy.symm
  change inclₗᵢ F (toLawOSₗᵢ F ((toIsingOSₗᵢ T c).equivRange.symm (suppInclₗᵢ hT x))) = _
  rw [h]

/-- **On supported family monomials**: `[a] ↦ [∏ X(f (j i))]` (the analogue of
`toLawEₗᵢ_isingVec`, same right side). -/
theorem toLawSuppₗᵢ_isingVec [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (a : FamMono T c.real)
    (ha : a.toPos.IsSupp) :
    toLawSuppₗᵢ F hT ⟨isingVec c a.toPos, isingVec_mem_suppOS c _ ha⟩ =
      ((OSVec.mk (monoL2 hd.out a) (lawSpan_le_halfV ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd.out F))
          (halfV (T := T) (posIdx T c.real) hd.out)) : lawE F) := by
  rw [toLawSuppₗᵢ_eq F hT _ (hvec a) (toIsingOSₗᵢ_hvec a), toLawOSₗᵢ_hvec, inclₗᵢ,
    completionₗᵢ_coe]
  rfl

/-- The map preserves the `isingOS` inner products. -/
theorem inner_toLawSuppₗᵢ [MomentScales d] (hT : LawL4.IsSuppDense T c.real) (x y : suppOS d c) :
    ⟪toLawSuppₗᵢ F hT x, toLawSuppₗᵢ F hT y⟫ = ⟪(x : isingOS d c), (y : isingOS d c)⟫ := by
  rw [LinearIsometry.inner_map_map, Submodule.coe_inner]

/-- **Every supported monomial has an image in the law with the moment inner products**:
`⟪E[p], E[q]⟫ = M(Θ p · q)`. -/
theorem inner_toLawSuppₗᵢ_isingVec [MomentScales d]
    (hT : LawL4.IsSuppDense T c.real) (p q : PosMono c.real)
    (hp : p.IsSupp) (hq : q.IsSupp) :
    ⟪toLawSuppₗᵢ F hT ⟨isingVec c p, isingVec_mem_suppOS c p hp⟩,
      toLawSuppₗᵢ F hT ⟨isingVec c q, isingVec_mem_suppOS c q hq⟩⟫ =
      isingMoment hd.out (p.k + q.k) (Fin.append p.A q.A)
        (Fin.append (fun i => p.f i ∘ c.real.τ) q.f) := by
  rw [inner_toLawSuppₗᵢ]
  exact inner_isingVec c p q

end Dense

/-! ## The chart vectors -/

section Chart

variable [hd : Fact (2 < d)] (c : ChartMirror d)

/-- The compact-support kernel of the Ising limit, for every chart mirror. -/
instance factCKernelIsing [MomentScales d]
    : Fact (IsPSDKernel (cKernel (isingMoment hd.out) c.real)) :=
  ⟨isPSDKernel_cKernel_ising hd.out c⟩

omit hd in
/-- A compactly supported monomial is supported in its canonical box. -/
theorem _root_.StatMech.Ising.Scaling.Transfer.CMono.isSupp_toPos (a : CMono c.real) :
    a.toPos.IsSupp :=
  fun i => a.supportedIn_box i

/-- **The chart-vector space embeds isometrically into `isingOS`**: `[a] ↦ isingVec a.toPos`. -/
noncomputable def cToIsingOSₗᵢ [MomentScales d] :
    KernelHilbert (cKernel (isingMoment hd.out) c.real) →ₗᵢ[ℂ] isingOS d c :=
  extendₗᵢ (gramMap (K := cKernel (isingMoment hd.out) c.real) fun a => isingVec c a.toPos)
    (inner_gramMap _ fun a b => inner_isingVec c a.toPos b.toPos)

theorem cToIsingOSₗᵢ_hvec [MomentScales d] (a : CMono c.real) :
    cToIsingOSₗᵢ c (hvec a) = isingVec c a.toPos := by
  rw [cToIsingOSₗᵢ, hvec, extendₗᵢ_coe, gramMap_kvec]

/-- **The chart-vector space lands in the supported part.** -/
theorem cToIsingOSₗᵢ_mem_suppOS [MomentScales d]
    (w : KernelHilbert (cKernel (isingMoment hd.out) c.real)) :
    cToIsingOSₗᵢ c w ∈ suppOS d c := by
  set S := (suppOS d c).comap (cToIsingOSₗᵢ c).toLinearMap
  have hS : IsClosed (S : Set (KernelHilbert (cKernel (isingMoment hd.out) c.real))) := by
    rw [Submodule.comap_coe]
    exact (isClosed_suppOS c).preimage (cToIsingOSₗᵢ c).continuous
  refine mem_of_hvec_mem S hS (fun a => ?_) w
  change cToIsingOSₗᵢ c (hvec a) ∈ suppOS d c
  rw [cToIsingOSₗᵢ_hvec]
  exact isingVec_mem_suppOS c _ (a.isSupp_toPos c)

/-- The chart-vector space into the supported part, a linear isometry. -/
noncomputable def cToSuppₗᵢ [MomentScales d] :
    KernelHilbert (cKernel (isingMoment hd.out) c.real) →ₗᵢ[ℂ] suppOS d c where
  toLinearMap := (cToIsingOSₗᵢ c).toLinearMap.codRestrict (suppOS d c) (cToIsingOSₗᵢ_mem_suppOS c)
  norm_map' w := (cToIsingOSₗᵢ c).norm_map w

theorem coe_cToSuppₗᵢ [MomentScales d] (w : KernelHilbert (cKernel (isingMoment hd.out) c.real)) :
    (cToSuppₗᵢ c w : isingOS d c) = cToIsingOSₗᵢ c w := rfl

variable {T : TestFamily d} {c} (F : FamilyReflection T c.real)

/-- **The chart vectors in the law**: the chart-vector space of #1127/#1165 maps isometrically into
the law's half-space reflection space, under `IsSuppDense` alone. -/
noncomputable def chartToLawEₗᵢ [MomentScales d] (hT : LawL4.IsSuppDense T c.real) :
    KernelHilbert (cKernel (isingMoment hd.out) c.real) →ₗᵢ[ℂ] lawE F :=
  (toLawSuppₗᵢ F hT).comp (cToSuppₗᵢ c)

theorem chartToLawEₗᵢ_hvec [MomentScales d] (hT : LawL4.IsSuppDense T c.real) (a : CMono c.real) :
    chartToLawEₗᵢ F hT (hvec a) =
      toLawSuppₗᵢ F hT ⟨isingVec c a.toPos, isingVec_mem_suppOS c _ (a.isSupp_toPos c)⟩ := by
  change toLawSuppₗᵢ F hT (cToSuppₗᵢ c (hvec a)) = _
  congr 1
  exact Subtype.ext (cToIsingOSₗᵢ_hvec c a)

theorem inner_chartToLawEₗᵢ [MomentScales d] (hT : LawL4.IsSuppDense T c.real)
    (v w : KernelHilbert (cKernel (isingMoment hd.out) c.real)) :
    ⟪chartToLawEₗᵢ F hT v, chartToLawEₗᵢ F hT w⟫ = ⟪v, w⟫ :=
  LinearIsometry.inner_map_map _ _ _

/-- **The chart vectors (`towerVec`, in particular of `rotTower`) have images in the law**, given by
their monomials. -/
theorem chartToLawEₗᵢ_towerVec [MomentScales d] (hT : LawL4.IsSuppDense T c.real) {B k : ℕ}
    (Tw : TestTower c.real B k) (a : Fin k → ℕ) (s : ℝ) :
    chartToLawEₗᵢ F hT (towerVec (isingMoment hd.out) Tw a s) =
      toLawSuppₗᵢ F hT ⟨isingVec c (CMono.of (fun j => Tw.f j (a j) s)
          (GoodT.tests fun j => Tw.good j (a j) s)).toPos,
        isingVec_mem_suppOS c _ (CMono.isSupp_toPos c _)⟩ :=
  chartToLawEₗᵢ_hvec F hT _

end Chart

end StatMech.Ising.Scaling.Law
