/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D

/-!
# The curved solenoidal–potential split on small balls in 3D (BR-10g, rung 2)

Let `Γ` be a continuous field of Christoffel-type symbols, symmetric in `i, j`, with `|Γᵏᵢⱼ| ≤ G`
on the closed ball of radius `r`, and let `Ω ⊆ ℝ³` lie in that ball, with `432 (G r)² < 1`. For a
1-form `u = (u_k)` the curved symmetric gradient is `(dˢ_g u)ᵢⱼ = (dˢu)ᵢⱼ − ∑ₖ Γᵏᵢⱼ u_k`
(`curvedSymGrad` of rung 1, #1570). This file proves, for every matrix field `h ∈ L²(Ω)`:

* `exists_curved_solenoidal_split` / `exists_curved_solenoidal_h10_split` (**curved split**):
  `h = hˢ + dˢ_g u` with `u ∈ H¹₀(Ω; ℝ³)` and `hˢ` `dx`-solenoidal for `dˢ_g`, that is
  `∫_Ω hˢ : dˢ_g w = 0` for every test field `w`; the field version gives the components of `u`
  as `MemH10On` functions whose weak Jacobian `D` enters `dˢ_g u = ½(D + Dᵀ) − Γ u` pointwise.
  Bounds: `‖dˢ_g u‖ ≤ ‖h‖`, `c₀ ‖Du‖² ≤ ‖h‖²` with `c₀ = 1/4 − 108 G² r²`.
* `curved_split_unique` (**uniqueness**): the potential `u ∈ H¹₀` (as an element of `h10Graph`)
  and the solenoidal part are unique.
* `curvedPotClosure_eq_range` (**closed range**): the `L²(Ω)`-closure of the curved potential
  tensors `dˢ_g w` (test `w`) is exactly `dˢ_g (H¹₀)`. This is where the curved Korn inequality
  enters (`curved_korn_h10`, extended from rung 1's `curved_korn` to the closure).
* `chrBound_christoffel`, `exists_metric_curved_split` (**from a metric**): the Christoffel
  symbols of a `C¹` symmetric invertible metric `g` meet the hypotheses on every ball with some
  `G`, so the split holds for `Γ = christoffel g` on all balls of radius `r ≤ r₀(g)`.

"Solenoidal" here means `dx`-solenoidal for `dˢ_g` (`IsDxCurvedSolenoidal`): orthogonal to the
curved potentials in the Euclidean `L²(dx)` Frobenius pairing. It is not the Riemannian condition
`δˢ_g s = 0`, which is orthogonality in `L²(dvol_g; g⁻¹ ⊗ g⁻¹)`; the two complements differ by
`s ↦ √(det g) g⁻¹ s g⁻¹`.

Here `H¹₀(Ω; ℝ³)` is `h10Graph Ω`: the closure of the graphs `(v, Dv)` of test fields in
`L²(Ω; ℝ³) × L²(Ω; M₃)`, i.e. the closure of the test fields in the `H¹` norm (the product norm
`max(‖u‖, ‖D‖)` is equivalent to the usual one). `exists_h10_components` shows that every element
of it has `MemH10On` components (`PoissonDirichlet`) with weak Jacobian its second entry.

## Scope

The main theorems take `ChrBound` (`Γ` continuous, symmetric, `|Γ| ≤ G` on the ball) as a hypothesis
on an arbitrary field `Γ`. For `Γ = christoffel g` with `g` a `C¹` symmetric invertible metric,
`chrBound_christoffel` derives it, but `G` comes from compactness and is not explicit in terms of
`C¹` norms of `g`. The gauge is the unweighted Euclidean `L²(dx)` one (Frobenius pairing), not the
Riemannian `L²(dvol_g)` one with `g`-traces; on a small ball the two differ by a bounded change of
inner product, which is not formalized. The ray identity `∫_γ dˢ_g u = 0` holds only when `Γ` is
`g`'s Christoffel field and `γ` a `g`-geodesic, which this file does not assume, and its use with
`CurvedGrazingGeodesicExistencePicard3D.christoffel` (which returns the acceleration, the negative
of `chrApply`) needs a sign bridge that is not built. Uniqueness is stated in `h10Graph`; uniqueness
among arbitrary `MemH10On` triples would need uniqueness of weak derivatives, not proved here. The
constant `c₀` is not sharp. Mathematics classical (Sharafutdinov 1994, Theorem 3.3.2;
Stefanov–Uhlmann–Vasy 2018, §3).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ContDiff
open MeasureTheory Filter Topology Matrix

namespace MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D

open MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D
open MathlibExt.Analysis.Scattering.CurvedSolenoidalGaugeCoercivity3D
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)

/-- Vector fields (1-forms) in `L²(Ω)`. -/
abbrev L2V (Ω : Set R3) : Type := Lp R3 2 (volume.restrict Ω)

/-- The hypotheses on `Γ`: continuous, symmetric in the lower indices, with `|Γᵏᵢⱼ(x)| ≤ G` on the
closed ball of radius `r`. `chrBound_christoffel` gives them for the Christoffel symbols of any `C¹`
symmetric invertible metric, with some `G`. -/
structure ChrBound (Γ : ChrField) (r G : ℝ) : Prop where
  cont : ∀ k i j, Continuous fun x => Γ x k i j
  bound : ∀ x, ‖x‖ ≤ r → ∀ k i j, |Γ x k i j| ≤ G
  symm : ∀ x k i j, Γ x k i j = Γ x k j i

/-- `Γ ≡ 0` satisfies the hypotheses with `G = 0` on every ball. -/
theorem chrBound_zero (r : ℝ) : ChrBound (fun _ _ _ _ => 0) r 0 :=
  ⟨fun _ _ _ => continuous_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ => rfl⟩

/-- The matrix `(∑ₖ Γᵏᵢⱼ(x) y_k)ᵢⱼ`. -/
def chrMat (Γ : ChrField) (x y : R3) : M3 := Matrix.of fun i j => ∑ k, Γ x k i j * y k

theorem gammaV_eq_chrMat (Γ : ChrField) (v : R3 → R3) (x : R3) :
    gammaV Γ v x = chrMat Γ x (v x) := rfl

theorem toE9_sub (A B : M3) : toE9 (A - B) = toE9 A - toE9 B := by
  ext p; simp

theorem norm_toE9_sq (A : M3) : ‖toE9 A‖ ^ 2 = frob A A := by
  rw [← real_inner_self_eq_norm_sq, inner_toE9]

theorem norm_sq_eq_sum (y : R3) : ‖y‖ ^ 2 = ∑ k, y k ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

theorem norm_chrMat_le {Γ : ChrField} {x : R3} {G : ℝ} (hG : ∀ k i j, |Γ x k i j| ≤ G)
    (y : R3) : ‖toE9 (chrMat Γ x y)‖ ≤ 6 * |G| * ‖y‖ := by
  have h1 := frob_gammaV_le (v := fun _ => y) hG
  rw [gammaV_eq_chrMat, ← norm_toE9_sq, ← norm_sq_eq_sum] at h1
  have h2 : ‖toE9 (chrMat Γ x y)‖ ^ 2 ≤ (6 * |G| * ‖y‖) ^ 2 := by
    have : (6 * |G| * ‖y‖) ^ 2 = 36 * G ^ 2 * ‖y‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
    rw [this]; nlinarith [sq_nonneg G, sq_nonneg ‖y‖, mul_nonneg (sq_nonneg G) (sq_nonneg ‖y‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem continuous_chrMat {Γ : ChrField} (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) :
    Continuous fun q : R3 × R3 => toE9 (chrMat Γ q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  simp only [chrMat, Matrix.of_apply]
  exact continuous_finsetSum _ fun k _ =>
    ((hΓ k p.1 p.2).comp continuous_fst).mul ((PiLp.continuous_apply 2 _ k).comp continuous_snd)

/-! ### The multiplication operator `u ↦ Γ u` on `L²(Ω)` -/

section GammaL2

variable {Ω : Set R3} {Γ : ChrField} {r G : ℝ}

theorem ae_bound (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) :
    ∀ᵐ x ∂(volume.restrict Ω), ∀ y : R3, ‖toE9 (chrMat Γ x y)‖ ≤ 6 * |G| * ‖y‖ := by
  refine ae_restrict_of_ae_restrict_of_subset hΩ ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx y
  exact norm_chrMat_le (hb.bound x (by simpa using hx)) y

theorem memLp_chr (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) (f : L2V Ω) :
    MemLp (fun x => toE9 (chrMat Γ x (f x))) 2 (volume.restrict Ω) := by
  refine (Lp.memLp f).of_le_mul (c := 6 * |G|) ?_ ?_
  · exact (continuous_chrMat hb.cont).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [ae_bound hΩ hb] with x hx
    exact hx (f x)

/-- The multiplication operator `u ↦ Γ u`, as a linear map `L²(Ω; ℝ³) → L²(Ω; M₃)`. -/
def gammaLin (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) : L2V Ω →ₗ[ℝ] L2M Ω where
  toFun f := (memLp_chr hΩ hb f).toLp _
  map_add' f g := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [(memLp_chr hΩ hb (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_chr hΩ hb f).toLp _) ((memLp_chr hΩ hb g).toLp _),
      (memLp_chr hΩ hb f).coeFn_toLp, (memLp_chr hΩ hb g).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply]
    ext p; simp [chrMat, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [(memLp_chr hΩ hb (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_chr hΩ hb f).toLp _), (memLp_chr hΩ hb f).coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply]
    ext p; simp only [chrMat, Matrix.of_apply, toE9_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The bounded multiplication operator `u ↦ Γ u` on `L²(Ω)`, `‖Γ u‖ ≤ 6 |G| ‖u‖`. -/
def gammaL2 (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) : L2V Ω →L[ℝ] L2M Ω :=
  (gammaLin hΩ hb).mkContinuous (6 * |G|) fun f => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_chr hΩ hb f).coeFn_toLp, ae_bound hΩ hb] with x h1 h2
    simp only [gammaLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1]; exact h2 (f x)

theorem coeFn_gammaL2 (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) (f : L2V Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), gammaL2 hΩ hb f x = toE9 (chrMat Γ x (f x)) :=
  (memLp_chr hΩ hb f).coeFn_toLp

/-- The curved symmetric gradient on pairs `(u, D)`: `T (u, D) = ½ (D + Dᵀ) − Γ u`. -/
def curvedT (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) :
    L2V Ω × L2M Ω →L[ℝ] L2M Ω :=
  (symL2 Ω).comp (ContinuousLinearMap.snd ℝ _ _) -
    (gammaL2 hΩ hb).comp (ContinuousLinearMap.fst ℝ _ _)

theorem coeFn_curvedT (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (p : L2V Ω × L2M Ω) : ∀ᵐ x ∂(volume.restrict Ω),
      curvedT hΩ hb p x = toE9 (symPart (ofE9 (p.2 x)) - chrMat Γ x (p.1 x)) := by
  filter_upwards [Lp.coeFn_sub (symL2 Ω p.2) (gammaL2 hΩ hb p.1), coeFn_symL2 p.2,
    coeFn_gammaL2 hΩ hb p.1] with x h1 h2 h3
  simp only [curvedT, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  rw [h1, Pi.sub_apply, h2, h3, toE9_sub]

end GammaL2

/-! ### `H¹₀(Ω; ℝ³)` as the closure of test-field graphs -/

section Graph

variable {Ω : Set R3} {v : R3 → R3}

theorem memLpV_of_test (hv : IsTestField Ω v) : MemLp v 2 (volume.restrict Ω) :=
  (hv.1.continuous.memLp_of_hasCompactSupport hv.2.1).restrict Ω

/-- The graphs `(v, Dv)` of test fields, as a subspace of `L²(Ω; ℝ³) × L²(Ω; M₃)`. -/
def graphSub (Ω : Set R3) : Submodule ℝ (L2V Ω × L2M Ω) where
  carrier := {p | ∃ v : R3 → R3, IsTestField Ω v ∧ (p.1 : R3 → R3) =ᵐ[volume.restrict Ω] v ∧
    (p.2 : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (jac v x)}
  zero_mem' := ⟨_, isTestField_zero Ω, by
      filter_upwards [Lp.coeFn_zero R3 2 (volume.restrict Ω)] with x hx
      rw [Prod.fst_zero, hx]; rfl, by
      filter_upwards [Lp.coeFn_zero E9 2 (volume.restrict Ω)] with x hx
      rw [Prod.snd_zero, hx, jac_zero]; ext p; simp⟩
  add_mem' := by
    rintro a b ⟨v, hv, ha1, ha2⟩ ⟨w, hw, hb1, hb2⟩
    refine ⟨_, hv.add hw, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add a.1 b.1, ha1, hb1] with x hx hax hbx
      rw [Prod.fst_add, hx, Pi.add_apply, hax, hbx]
    · filter_upwards [Lp.coeFn_add a.2 b.2, ha2, hb2] with x hx hax hbx
      rw [Prod.snd_add, hx, Pi.add_apply, hax, hbx, jac_add hv.differentiable hw.differentiable]
      ext p; simp
  smul_mem' := by
    rintro c a ⟨v, hv, ha1, ha2⟩
    refine ⟨_, hv.const_smul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c a.1, ha1] with x hx hax
      rw [Prod.smul_fst, hx, Pi.smul_apply, hax]
    · filter_upwards [Lp.coeFn_smul c a.2, ha2] with x hx hax
      rw [Prod.smul_snd, hx, Pi.smul_apply, hax, jac_const_smul hv.differentiable]
      ext p; simp

/-- **`H¹₀(Ω; ℝ³)`**: the closure of the test-field graphs `(v, Dv)` in
`L²(Ω; ℝ³) × L²(Ω; M₃)`, i.e. the closure of the test fields in the `H¹` norm. -/
def h10Graph (Ω : Set R3) : Submodule ℝ (L2V Ω × L2M Ω) := (graphSub Ω).topologicalClosure

instance (Ω : Set R3) : CompleteSpace (h10Graph Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The graph of a test field. -/
def graphOf (hv : IsTestField Ω v) : L2V Ω × L2M Ω :=
  ((memLpV_of_test hv).toLp v, hv.memLp_jac.toLp _)

theorem graphOf_mem (hv : IsTestField Ω v) : graphOf hv ∈ graphSub Ω :=
  ⟨v, hv, (memLpV_of_test hv).coeFn_toLp, hv.memLp_jac.coeFn_toLp⟩

theorem eq_graphOf {p : L2V Ω × L2M Ω} (hv : IsTestField Ω v)
    (h1 : (p.1 : R3 → R3) =ᵐ[volume.restrict Ω] v)
    (h2 : (p.2 : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (jac v x)) : p = graphOf hv :=
  Prod.ext (Lp.ext_iff.2 (h1.trans (memLpV_of_test hv).coeFn_toLp.symm))
    (Lp.ext_iff.2 (h2.trans hv.memLp_jac.coeFn_toLp.symm))

/-- The second entry of an element of `H¹₀` lies in #1559's `h10Jac Ω`. -/
theorem snd_mem_h10Jac {p : L2V Ω × L2M Ω} (hp : p ∈ h10Graph Ω) : p.2 ∈ h10Jac Ω := by
  have hsub : (graphSub Ω : Set (L2V Ω × L2M Ω)) ⊆
      (Prod.snd : L2V Ω × L2M Ω → L2M Ω) ⁻¹' (h10Jac Ω : Set (L2M Ω)) := by
    rintro q ⟨v, hv, -, h2⟩
    exact Submodule.le_topologicalClosure _ ⟨v, hv, h2⟩
  have hcl : IsClosed ((Prod.snd : L2V Ω × L2M Ω → L2M Ω) ⁻¹' (h10Jac Ω : Set (L2M Ω))) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_snd
  have hp' : p ∈ closure (graphSub Ω : Set (L2V Ω × L2M Ω)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hp
  exact hcl.closure_subset_iff.2 hsub hp'

end Graph

/-! ### Curved Korn and Poincaré on `H¹₀` -/

section Korn

variable {Ω : Set R3} {Γ : ChrField} {r G : ℝ} {v : R3 → R3}

theorem setIntegral_eq_of_test (hv : IsTestField Ω v) {f : R3 → ℝ}
    (hf : ∀ x, x ∉ tsupport v → f x = 0) : ∫ x in Ω, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun h => hx (hv.2.2 h)

theorem norm_sq_toLpV (hv : IsTestField Ω v) :
    ‖(memLpV_of_test hv).toLp v‖ ^ 2 = ∫ x, ∑ k, v x k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← setIntegral_eq_of_test hv (f := fun x => ∑ k, v x k ^ 2)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])]
  refine integral_congr_ae ?_
  filter_upwards [(memLpV_of_test hv).coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, norm_sq_eq_sum]

theorem norm_sq_toLpJac (hv : IsTestField Ω v) :
    ‖hv.memLp_jac.toLp _‖ ^ 2 = ∫ x, frob (jac v x) (jac v x) := by
  rw [norm_sq_eq_setIntegral_frob hv.memLp_jac.coeFn_toLp,
    setIntegral_eq_of_test hv (f := fun x => frob (jac v x) (jac v x))
      (fun x hx => by simp [frob, jac_eq_zero_of_notMem_tsupport hx])]

/-- **Poincaré for test fields**, whole-vector form: `∫ |v|² ≤ 4 r² ∫ |Dv|²` when `tsupport v` lies
in the ball of radius `r`. -/
theorem integral_sum_sq_le {r : ℝ} (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v)
    (hr : ∀ x ∈ tsupport v, ‖x‖ ≤ r) :
    ∫ x, ∑ k, v x k ^ 2 ≤ 4 * r ^ 2 * ∫ x, frob (jac v x) (jac v x) := by
  have hk : ∀ k : Fin 3, ∫ x, v x k ^ 2 ≤ 4 * r ^ 2 * ∫ x, jac v x k 0 ^ 2 := by
    intro k
    have hts : tsupport (fun z => v z k) ⊆ tsupport v :=
      tsupport_comp_subset (g := fun y : R3 => y k) (by simp) v
    exact integral_sq_le_poincare (contDiff_component (hv.of_le (by norm_num)) k)
      (hasCompactSupport_component hc k) (fun x hx => hr x (hts hx))
  have hint : ∀ k : Fin 3, Integrable fun x => v x k ^ 2 := fun k =>
    (((PiLp.continuous_apply 2 _ k).comp hv.continuous).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hintJ : ∀ k : Fin 3, Integrable fun x => jac v x k 0 ^ 2 := fun k =>
    ((continuous_jac_apply hv (by simp) k 0).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hc fun x hx => by simp [jac_eq_zero_of_notMem_tsupport hx])
  rw [integral_finsetSum _ fun k _ => hint k]
  calc ∑ k, ∫ x, v x k ^ 2 ≤ ∑ k : Fin 3, 4 * r ^ 2 * ∫ x, jac v x k 0 ^ 2 :=
        Finset.sum_le_sum fun k _ => hk k
    _ = 4 * r ^ 2 * ∫ x, ∑ k, jac v x k 0 ^ 2 := by
        rw [integral_finsetSum _ fun k _ => hintJ k, Finset.mul_sum]
    _ ≤ 4 * r ^ 2 * ∫ x, frob (jac v x) (jac v x) :=
        mul_le_mul_of_nonneg_left
          (integral_mono (integrable_finsetSum _ fun k _ => hintJ k)
            (integrable_frob_jac hv hc) fun x => sum_jac_sq_le_frob v x) (by positivity)

theorem curvedT_graphOf_ae (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hv : IsTestField Ω v) : ∀ᵐ x ∂(volume.restrict Ω),
      curvedT hΩ hb (graphOf hv) x = toE9 (curvedSymGrad Γ v x) := by
  filter_upwards [coeFn_curvedT hΩ hb (graphOf hv), (memLpV_of_test hv).coeFn_toLp,
    hv.memLp_jac.coeFn_toLp] with x h1 h2 h3
  rw [h1]
  simp only [graphOf]
  rw [h2, h3, ofE9_toE9, curvedSymGrad, gammaV_eq_chrMat, symGrad]

theorem norm_sq_curvedT_graphOf (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hv : IsTestField Ω v) :
    ‖curvedT hΩ hb (graphOf hv)‖ ^ 2 = ∫ x, frob (curvedSymGrad Γ v x) (curvedSymGrad Γ v x) := by
  rw [norm_sq_eq_setIntegral_frob (curvedT_graphOf_ae hΩ hb hv),
    setIntegral_eq_of_test hv (f := fun x => frob (curvedSymGrad Γ v x) (curvedSymGrad Γ v x))
      (fun x hx => by
        simp [frob, curvedSymGrad, symGrad_eq_zero_of_notMem hx, gammaV_eq_zero_of_notMem hx])]

/-- Curved Korn and Poincaré on the graph of a test field. -/
theorem korn_graphOf (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hv : IsTestField Ω v) :
    (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖(graphOf hv).2‖ ^ 2 ≤ ‖curvedT hΩ hb (graphOf hv)‖ ^ 2 ∧
      ‖(graphOf hv).1‖ ^ 2 ≤ 4 * r ^ 2 * ‖(graphOf hv).2‖ ^ 2 := by
  have hr : ∀ x ∈ tsupport v, ‖x‖ ≤ r := fun x hx => by
    simpa using hΩ (hv.2.2 hx)
  have e1 : (graphOf hv).1 = (memLpV_of_test hv).toLp v := rfl
  have e2 : (graphOf hv).2 = hv.memLp_jac.toLp _ := rfl
  rw [e1, e2, norm_sq_curvedT_graphOf hΩ hb hv, norm_sq_toLpJac hv, norm_sq_toLpV hv]
  exact ⟨curved_korn hv.contDiff_two hv.2.1 hr hb.cont hb.bound,
    integral_sum_sq_le hv.contDiff_two hv.2.1 hr⟩

/-- **Curved Korn and Poincaré on `H¹₀`.** For `(u, D) ∈ h10Graph Ω`,
`(1/4 − 108 G² r²) ‖D‖² ≤ ‖dˢ_g (u, D)‖²` and `‖u‖² ≤ 4 r² ‖D‖²`. -/
theorem curved_korn_h10 (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    {p : L2V Ω × L2M Ω} (hp : p ∈ h10Graph Ω) :
    (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖p.2‖ ^ 2 ≤ ‖curvedT hΩ hb p‖ ^ 2 ∧
      ‖p.1‖ ^ 2 ≤ 4 * r ^ 2 * ‖p.2‖ ^ 2 := by
  have c1 : Continuous fun p : L2V Ω × L2M Ω => ‖p.1‖ ^ 2 := continuous_fst.norm.pow 2
  have c2 : Continuous fun p : L2V Ω × L2M Ω => ‖p.2‖ ^ 2 := continuous_snd.norm.pow 2
  have c3 : Continuous fun p : L2V Ω × L2M Ω => ‖curvedT hΩ hb p‖ ^ 2 :=
    (curvedT hΩ hb).continuous.norm.pow 2
  have hclosed : IsClosed {p : L2V Ω × L2M Ω |
      (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖p.2‖ ^ 2 ≤ ‖curvedT hΩ hb p‖ ^ 2 ∧
        ‖p.1‖ ^ 2 ≤ 4 * r ^ 2 * ‖p.2‖ ^ 2} :=
    (isClosed_le (continuous_const.mul c2) c3).inter (isClosed_le c1 (continuous_const.mul c2))
  have hcl : p ∈ closure (graphSub Ω : Set (L2V Ω × L2M Ω)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hp
  refine (hclosed.closure_subset_iff.2 ?_) hcl
  rintro q ⟨v, hv, h1, h2⟩
  rw [eq_graphOf hv h1 h2]
  exact korn_graphOf hΩ hb hv

/-- **Coercivity of `dˢ_g` on `H¹₀`.** If `432 (G r)² < 1`, then
`‖(u, D)‖ ≤ (2|r| + 1)/√c₀ · ‖dˢ_g (u, D)‖` on `h10Graph Ω`. -/
theorem norm_le_curvedT (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) {p : L2V Ω × L2M Ω} (hp : p ∈ h10Graph Ω) :
    ‖p‖ ≤ (2 * |r| + 1) / Real.sqrt (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖curvedT hΩ hb p‖ := by
  set c₀ := 1 / 4 - 108 * G ^ 2 * r ^ 2
  have hc₀ : 0 < c₀ := curved_korn_pos hsmall
  have hs : 0 < Real.sqrt c₀ := Real.sqrt_pos.2 hc₀
  obtain ⟨hK, hP⟩ := curved_korn_h10 hΩ hb hp
  have h2 : Real.sqrt c₀ * ‖p.2‖ ≤ ‖curvedT hΩ hb p‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt hc₀.le]
  have h1 : ‖p.1‖ ≤ 2 * |r| * ‖p.2‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, sq_abs]; linarith
  have hmax : ‖p‖ ≤ (2 * |r| + 1) * ‖p.2‖ := by
    rw [Prod.norm_def]
    refine max_le (h1.trans ?_) ?_ <;> nlinarith [norm_nonneg p.2, abs_nonneg r]
  calc ‖p‖ ≤ (2 * |r| + 1) * ‖p.2‖ := hmax
    _ ≤ (2 * |r| + 1) * (‖curvedT hΩ hb p‖ / Real.sqrt c₀) := by
        gcongr; rw [le_div_iff₀ hs]; linarith
    _ = _ := by ring

end Korn

/-! ### Closed range and the split -/

section Split

variable {Ω : Set R3} {Γ : ChrField} {r G : ℝ}

/-- `dˢ_g` restricted to `H¹₀`. -/
def curvedTH (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G) :
    h10Graph Ω →L[ℝ] L2M Ω :=
  (curvedT hΩ hb).comp (h10Graph Ω).subtypeL

theorem isClosed_range_curvedTH (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) : IsClosed (Set.range (curvedTH hΩ hb)) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (2 * |r| + 1) / Real.sqrt (1 / 4 - 108 * G ^ 2 * r ^ 2) :=
    ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have hbd : ∀ x : h10Graph Ω, ‖x‖ ≤ K.toNNReal * ‖curvedTH hΩ hb x‖ := fun x => by
    rw [Real.coe_toNNReal _ hK, hKdef]
    exact norm_le_curvedT hΩ hb hsmall x.2
  exact ((curvedTH hΩ hb).antilipschitz_of_bound hbd).isClosed_range
    (curvedTH hΩ hb).uniformContinuous

/-- The curved potential tensors `dˢ_g w` of test fields on `Ω`, in `L²(Ω)`. -/
def curvedPotSet (Ω : Set R3) (Γ : ChrField) : Set (L2M Ω) :=
  {g | ∃ w : R3 → R3, IsTestField Ω w ∧
    (g : R3 → E9) =ᵐ[volume.restrict Ω] fun x => toE9 (curvedSymGrad Γ w x)}

/-- The `L²(Ω)`-closure of the curved potential tensors. -/
def curvedPotClosure (Ω : Set R3) (Γ : ChrField) : Submodule ℝ (L2M Ω) :=
  (Submodule.span ℝ (curvedPotSet Ω Γ)).topologicalClosure

instance (Ω : Set R3) (Γ : ChrField) : CompleteSpace (curvedPotClosure Ω Γ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **Closed range.** The `L²(Ω)`-closure of the curved potential tensors `dˢ_g w` is exactly
`dˢ_g (H¹₀)`. -/
theorem curvedPotClosure_eq_range (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) :
    curvedPotClosure Ω Γ = LinearMap.range (curvedTH hΩ hb : h10Graph Ω →ₗ[ℝ] L2M Ω) := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_curvedTH hΩ hb hsmall)
    rw [Submodule.span_le]
    rintro g ⟨w, hw, hg⟩
    refine ⟨⟨graphOf hw, Submodule.le_topologicalClosure _ (graphOf_mem hw)⟩, ?_⟩
    refine Lp.ext_iff.2 ?_
    simp only [ContinuousLinearMap.coe_coe, curvedTH, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    filter_upwards [curvedT_graphOf_ae hΩ hb hw, hg] with x h1 h2
    rw [h1, h2]
  · rintro _ ⟨⟨p, hp⟩, rfl⟩
    have hsub : (graphSub Ω : Set (L2V Ω × L2M Ω)) ⊆
        curvedT hΩ hb ⁻¹' (curvedPotClosure Ω Γ : Set (L2M Ω)) := by
      rintro q ⟨v, hv, h1, h2⟩
      rw [eq_graphOf hv h1 h2]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨v, hv, curvedT_graphOf_ae hΩ hb hv⟩)
    have hcl : IsClosed (curvedT hΩ hb ⁻¹' (curvedPotClosure Ω Γ : Set (L2M Ω))) :=
      (Submodule.isClosed_topologicalClosure _).preimage (curvedT hΩ hb).continuous
    have hp' : p ∈ closure (graphSub Ω : Set (L2V Ω × L2M Ω)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hp
    exact hcl.closure_subset_iff.2 hsub hp'

/-- **`dx`-solenoidal for `dˢ_g`**: `∫_Ω s : dˢ_g w dx = 0` for every test field `w`, i.e. `s` is
orthogonal to the curved potentials in the Euclidean `L²(dx)` Frobenius pairing. This is NOT the
Riemannian condition `δˢ_g s = 0` (orthogonality in `L²(dvol_g; g⁻¹ ⊗ g⁻¹)`); the two complements
differ by `s ↦ √(det g) g⁻¹ s g⁻¹`. -/
def IsDxCurvedSolenoidal (Ω : Set R3) (Γ : ChrField) (s : L2M Ω) : Prop :=
  ∀ w : R3 → R3, IsTestField Ω w → ∫ x in Ω, frob (ofE9 (s x)) (curvedSymGrad Γ w x) = 0

theorem memLp_curvedSymGrad (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) {w : R3 → R3}
    (hw : IsTestField Ω w) :
    MemLp (fun x => toE9 (curvedSymGrad Γ w x)) 2 (volume.restrict Ω) :=
  memLp_toE9 Ω (fun i j => by
      simp only [curvedSymGrad, Matrix.sub_apply]
      exact (continuous_symGrad_apply hw.contDiff_two i j).sub
        (continuous_gammaV_apply hw.contDiff_two.continuous hΓ i j))
    (HasCompactSupport.intro hw.2.1 fun x hx => by
      rw [curvedSymGrad, symGrad_eq_zero_of_notMem hx, gammaV_eq_zero_of_notMem hx]
      ext p; simp)

theorem isDxCurvedSolenoidal_iff_mem_orthogonal
    (hΓ : ∀ k i j, Continuous fun x => Γ x k i j) (s : L2M Ω) :
    IsDxCurvedSolenoidal Ω Γ s ↔ s ∈ (curvedPotClosure Ω Γ)ᗮ := by
  have hpair : ∀ (w : R3 → R3) (hw : IsTestField Ω w),
      ⟪(memLp_curvedSymGrad hΓ hw).toLp _, s⟫_ℝ =
        ∫ x in Ω, frob (ofE9 (s x)) (curvedSymGrad Γ w x) := by
    intro w hw
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_curvedSymGrad hΓ hw).coeFn_toLp] with x hx
    rw [hx, inner_toE9_left]
    simp only [frob]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro hs
    rw [Submodule.mem_orthogonal']
    have hker : curvedPotClosure Ω Γ ≤
        LinearMap.ker ((innerSL ℝ s : L2M Ω →L[ℝ] ℝ) : L2M Ω →ₗ[ℝ] ℝ) := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (ContinuousLinearMap.isClosed_ker (innerSL ℝ s))
      rw [Submodule.span_le]
      rintro g ⟨w, hw, hg⟩
      have hgeq : g = (memLp_curvedSymGrad hΓ hw).toLp _ :=
        Lp.ext_iff.2 (hg.trans (memLp_curvedSymGrad hΓ hw).coeFn_toLp.symm)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      rw [hgeq, real_inner_comm, hpair w hw]
      exact hs w hw
    intro g hg
    have := hker hg
    simpa [real_inner_comm] using this
  · intro hs w hw
    rw [← hpair w hw]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (Submodule.subset_span
        (show (memLp_curvedSymGrad hΓ hw).toLp _ ∈ curvedPotSet Ω Γ from
          ⟨w, hw, (memLp_curvedSymGrad hΓ hw).coeFn_toLp⟩))) hs

/-- **Curved solenoidal–potential split.** If `Ω` lies in the closed ball of radius `r`,
`|Γ| ≤ G` there and `432 (G r)² < 1`, every `h ∈ L²(Ω)` splits as `h = hˢ + dˢ_g p` with
`p = (u, Du) ∈ H¹₀(Ω; ℝ³)` and `hˢ` `dx`-solenoidal for `dˢ_g`; `‖dˢ_g p‖ ≤ ‖h‖` and
`(1/4 − 108 G² r²) ‖Du‖² ≤ ‖h‖²`. -/
theorem exists_curved_solenoidal_split (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) (h : L2M Ω) :
    ∃ p ∈ h10Graph Ω, IsDxCurvedSolenoidal Ω Γ (h - curvedT hΩ hb p) ∧
      ‖curvedT hΩ hb p‖ ≤ ‖h‖ ∧ (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖p.2‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  obtain ⟨Gp, hG, Z, hZ, hsum⟩ := (curvedPotClosure Ω Γ).exists_add_mem_mem_orthogonal h
  have hG' := hG
  rw [curvedPotClosure_eq_range hΩ hb hsmall] at hG'
  obtain ⟨⟨p, hp⟩, hpG⟩ := hG'
  simp only [ContinuousLinearMap.coe_coe, curvedTH, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] at hpG
  subst hpG
  have hZeq : h - curvedT hΩ hb p = Z := by rw [hsum]; abel
  have horth : ⟪curvedT hΩ hb p, Z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hG hZ
  have hpy : ‖h‖ * ‖h‖ = ‖curvedT hΩ hb p‖ * ‖curvedT hΩ hb p‖ + ‖Z‖ * ‖Z‖ := by
    rw [hsum]; exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hle : ‖curvedT hΩ hb p‖ ≤ ‖h‖ := by
    nlinarith [norm_nonneg h, norm_nonneg (curvedT hΩ hb p), norm_nonneg Z, mul_self_nonneg ‖Z‖]
  refine ⟨p, hp, ?_, hle, ?_⟩
  · rw [hZeq, isDxCurvedSolenoidal_iff_mem_orthogonal hb.cont]
    exact hZ
  · have hK := (curved_korn_h10 hΩ hb hp).1
    have : ‖curvedT hΩ hb p‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith

/-- **Uniqueness of the curved split.** If `h = s₁ + dˢ_g p₁ = s₂ + dˢ_g p₂` with `pₖ ∈ H¹₀` and
`sₖ` `dx`-solenoidal for `dˢ_g`, then `p₁ = p₂` and `s₁ = s₂`. -/
theorem curved_split_unique (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) {s₁ s₂ : L2M Ω} {p₁ p₂ : L2V Ω × L2M Ω}
    (hp₁ : p₁ ∈ h10Graph Ω) (hp₂ : p₂ ∈ h10Graph Ω) (hs₁ : IsDxCurvedSolenoidal Ω Γ s₁)
    (hs₂ : IsDxCurvedSolenoidal Ω Γ s₂)
    (heq : s₁ + curvedT hΩ hb p₁ = s₂ + curvedT hΩ hb p₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  rw [isDxCurvedSolenoidal_iff_mem_orthogonal hb.cont] at hs₁ hs₂
  have hd : p₁ - p₂ ∈ h10Graph Ω := Submodule.sub_mem _ hp₁ hp₂
  have hmem : curvedT hΩ hb (p₁ - p₂) ∈ curvedPotClosure Ω Γ := by
    rw [curvedPotClosure_eq_range hΩ hb hsmall]
    exact ⟨⟨p₁ - p₂, hd⟩, rfl⟩
  have hperp : curvedT hΩ hb (p₁ - p₂) ∈ (curvedPotClosure Ω Γ)ᗮ := by
    have : curvedT hΩ hb (p₁ - p₂) = s₂ - s₁ := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm]
      exact heq
    rw [this]
    exact Submodule.sub_mem _ hs₂ hs₁
  have hzero : curvedT hΩ hb (p₁ - p₂) = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hmem hperp)
  have hp : p₁ = p₂ := by
    have h := norm_le_curvedT hΩ hb hsmall hd
    rw [hzero, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  refine ⟨hp, ?_⟩
  subst hp
  exact add_right_cancel heq

/-- **Sanity instance.** For a test field `w`, the curved split of `dˢ_g w` is the trivial one:
its potential is the graph of `w` and its solenoidal part is `0`. -/
theorem curved_split_of_curvedSymGrad (hΩ : Ω ⊆ Metric.closedBall 0 r) (hb : ChrBound Γ r G)
    (hsmall : 432 * (G * r) ^ 2 < 1) {w : R3 → R3} (hw : IsTestField Ω w) {s : L2M Ω}
    {p : L2V Ω × L2M Ω} (hp : p ∈ h10Graph Ω) (hs : IsDxCurvedSolenoidal Ω Γ s)
    (heq : curvedT hΩ hb (graphOf hw) = s + curvedT hΩ hb p) : p = graphOf hw ∧ s = 0 := by
  have h0 : IsDxCurvedSolenoidal Ω Γ 0 :=
    (isDxCurvedSolenoidal_iff_mem_orthogonal hb.cont 0).2 (Submodule.zero_mem _)
  exact curved_split_unique hΩ hb hsmall hp (Submodule.le_topologicalClosure _ (graphOf_mem hw))
    hs h0 (by rw [← heq, zero_add])

end Split

/-! ### The potential is an `H¹₀` field -/

section H10Field

variable {Ω : Set R3} {Γ : ChrField} {r G : ℝ}

/-- The `i`-th component, `L²(Ω; ℝ³) → L²(Ω)`. -/
def projL2 (Ω : Set R3) (i : Fin 3) : L2V Ω →L[ℝ] L2R Ω :=
  ContinuousLinearMap.compLpL 2 (volume.restrict Ω) (EuclideanSpace.proj i)

theorem coeFn_projL2 (f : L2V Ω) (i : Fin 3) :
    ∀ᵐ x ∂(volume.restrict Ω), projL2 Ω i f x = f x i :=
  ContinuousLinearMap.coeFn_compLp _ f

/-- **The components of an element of `H¹₀` are `H¹₀` functions.** For `p = (u, D) ∈ h10Graph Ω`,
each component `uᵢ` (as an element of `L²(Ω)`) is `MemH10On Ω` and `D(i, j) = ∂ⱼ uᵢ` weakly on
`Ω`. -/
theorem exists_h10_components {p : L2V Ω × L2M Ω} (hp : p ∈ h10Graph Ω) :
    (∀ i, MemH10On Ω (projL2 Ω i p.1)) ∧
      ∀ i j, IsWeakPartialDerivOn Ω j (projL2 Ω i p.1) (fun x => p.2 x (i, j)) := by
  have hcl : p ∈ closure (graphSub Ω : Set (L2V Ω × L2M Ω)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨q, hqmem, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose V hV hV1 hV2 using hqmem
  have hlim1 : Tendsto (fun k => (q k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hlim2 : Tendsto (fun k => (q k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  set U : Fin 3 → L2R Ω := fun i => projL2 Ω i p.1 with hU_def
  have hU : ∀ i, Tendsto (fun k => projL2 Ω i (q k).1) atTop (𝓝 (U i)) := fun i =>
    ((projL2 Ω i).continuous.tendsto _).comp hlim1
  have hcomp : ∀ k i, (projL2 Ω i (q k).1 : R3 → ℝ) =ᵐ[volume.restrict Ω] fun x => V k x i :=
    fun k i => by
      filter_upwards [coeFn_projL2 (q k).1 i, hV1 k] with x hx h1
      rw [hx, h1]
  have hweak : ∀ i j, IsWeakPartialDerivOn Ω j (U i) (fun x => p.2 x (i, j)) := by
    intro i j ψ hψ
    set e : R3 := EuclideanSpace.single j 1
    set g : R3 → ℝ := fun x => fderiv ℝ ψ x e
    have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hgc : Continuous g := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgcs : HasCompactSupport g := hψ.2.1.fderiv_apply (𝕜 := ℝ) e
    have hgm : MemLp g 2 (volume.restrict Ω) := (hgc.memLp_of_hasCompactSupport hgcs).restrict Ω
    set Gf : L2R Ω := hgm.toLp _
    set pr : Fin 3 × Fin 3 := (i, j)
    have hΨc : Continuous fun x => ψ x • EuclideanSpace.single pr (1 : ℝ) :=
      hψ.1.continuous.smul continuous_const
    have hΨm : MemLp (fun x => ψ x • EuclideanSpace.single pr (1 : ℝ)) 2 (volume.restrict Ω) :=
      (hΨc.memLp_of_hasCompactSupport (hψ.2.1.smul_right)).restrict Ω
    set Ψ : L2M Ω := hΨm.toLp _
    have hinnerU : ∀ F : L2R Ω, ⟪F, Gf⟫_ℝ = ∫ x in Ω, F x * g x := fun F => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgm.coeFn_toLp] with x hx
      rw [hx]; simp [mul_comm]
    have hinnerD : ∀ F : L2M Ω, ⟪F, Ψ⟫_ℝ = ∫ x in Ω, F x (i, j) * ψ x := fun F => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΨm.coeFn_toLp] with x hx
      rw [hx, inner_smul_right, EuclideanSpace.inner_single_right]
      simp [pr, mul_comm]
    have hψ0 : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
    have hk : ∀ k, ⟪projL2 Ω i (q k).1, Gf⟫_ℝ = -⟪(q k).2, Ψ⟫_ℝ := by
      intro k
      have hvi : ∀ x, x ∉ Ω → V k x i = 0 := fun x hx => by
        simp [(hV k).eq_zero_of_notMem hx]
      have hfi := contDiff_component (hV k).1 i
      have hfic := hasCompactSupport_component (hV k).2.1 i
      have hfd : Differentiable ℝ (fun z => V k z i) := hfi.differentiable (by simp)
      have hA : ∫ x in Ω, projL2 Ω i (q k).1 x * g x = ∫ x, V k x i * g x := by
        rw [show (∫ x, V k x i * g x) = ∫ x in Ω, V k x i * g x from
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hvi x hx]).symm]
        refine integral_congr_ae ?_
        filter_upwards [hcomp k i] with x hx
        simp only [hx]
      have hC : ∫ x in Ω, (q k).2 x (i, j) * ψ x = ∫ x, jac (V k) x i j * ψ x := by
        rw [show (∫ x, jac (V k) x i j * ψ x) = ∫ x in Ω, jac (V k) x i j * ψ x from
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ0 x hx]).symm]
        refine integral_congr_ae ?_
        filter_upwards [hV2 k] with x hx
        simp [hx]
      have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure R3)) (f := fun z => V k z i) (g := ψ) (v := e)
        ((((hfi.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
        ((hfi.continuous.mul hgc).integrable_of_hasCompactSupport hgcs.mul_left)
        ((hfi.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
        (fun x _ => hfd x) (fun x _ => hψd x)
      rw [hinnerU, hinnerD, hA, hC]
      exact hIBP
    have hL : Tendsto (fun k => ⟪projL2 Ω i (q k).1, Gf⟫_ℝ) atTop (𝓝 ⟪U i, Gf⟫_ℝ) :=
      (hU i).inner tendsto_const_nhds
    have hR' : Tendsto (fun k => -⟪(q k).2, Ψ⟫_ℝ) atTop (𝓝 (-⟪p.2, Ψ⟫_ℝ)) :=
      (hlim2.inner tendsto_const_nhds).neg
    have heq := tendsto_nhds_unique (hL.congr hk) hR'
    rw [hinnerU, hinnerD] at heq
    exact heq
  have hconv : ∀ i, Tendsto (fun k => eLpNorm (fun x => V k x i - U i x) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    intro i
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hU i)
    refine h.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hcomp k i] with x hx
    simp only [Pi.sub_apply, hx]
  have hjconv : ∀ i j, Tendsto (fun k => eLpNorm (fun x => jac (V k) x i j - p.2 x (i, j)) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    intro i j
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun k => ?_
    have hmeas : AEStronglyMeasurable (fun x => ((q k).2 x - p.2 x) (i, j))
        (volume.restrict Ω) :=
      (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (q k).2).sub (Lp.aestronglyMeasurable p.2))
    rw [eLpNorm_congr_ae (g := fun x => ((q k).2 x - p.2 x) (i, j)) (by
      filter_upwards [hV2 k] with x hx
      simp [hx])]
    exact eLpNorm_mono_ae hmeas (Eventually.of_forall fun x => PiLp.norm_apply_le _ _)
  refine ⟨fun i => ⟨Lp.memLp _, fun j x => p.2 x (i, j), fun j => ⟨?_, hweak i j⟩,
    fun k x => V k x i, fun k => (hV k).isTestFunctionOn_component i, hconv i,
    fun j => hjconv i j⟩, hweak⟩
  exact (EuclideanSpace.proj (i, j) : E9 →L[ℝ] ℝ).comp_memLp' (Lp.memLp p.2)

/-- **Curved split with an `H¹₀` potential field.** Under the hypotheses of
`exists_curved_solenoidal_split`, every `h ∈ L²(Ω)` is `hˢ + dˢ_g u`: there are
`u : Fin 3 → ℝ³ → ℝ` with each `uᵢ ∈ H¹₀(Ω)` (`MemH10On`), a matrix field `D ∈ L²(Ω)` with
`D(i, j) = ∂ⱼ uᵢ` weakly on `Ω`, and a `dx`-solenoidal for `dˢ_g` `hˢ`, such that a.e. on `Ω`
`h = hˢ + ½ (D + Dᵀ) − Γ u`, where `(Γ u)ᵢⱼ = ∑ₖ Γᵏᵢⱼ u_k`. Moreover
`(1/4 − 108 G² r²) ‖D‖² ≤ ‖h‖²`. -/
theorem exists_curved_solenoidal_h10_split (hΩ : Ω ⊆ Metric.closedBall 0 r)
    (hb : ChrBound Γ r G) (hsmall : 432 * (G * r) ^ 2 < 1) (h : L2M Ω) :
    ∃ (u : Fin 3 → R3 → ℝ) (D s : L2M Ω), (∀ i, MemH10On Ω (u i)) ∧
      (∀ i j, IsWeakPartialDerivOn Ω j (u i) (fun x => D x (i, j))) ∧
      IsDxCurvedSolenoidal Ω Γ s ∧
      (∀ᵐ x ∂(volume.restrict Ω), ofE9 (h x) =
        ofE9 (s x) + (symPart (ofE9 (D x)) - Matrix.of fun i j => ∑ k, Γ x k i j * u k x)) ∧
      (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖D‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  obtain ⟨p, hp, hsol, -, hD⟩ := exists_curved_solenoidal_split hΩ hb hsmall h
  obtain ⟨hu, hweak⟩ := exists_h10_components hp
  refine ⟨fun i => projL2 Ω i p.1, p.2, h - curvedT hΩ hb p, hu, hweak, hsol, ?_, hD⟩
  filter_upwards [Lp.coeFn_sub h (curvedT hΩ hb p), coeFn_curvedT hΩ hb p,
    ae_all_iff.2 fun i => coeFn_projL2 p.1 i] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2]
  ext a b
  simp [chrMat, h3]

end H10Field

/-! ### The hypotheses from an actual metric -/

section Metric


/-- Entries of `(g x)⁻¹` are continuous where `det g ≠ 0`. -/
theorem continuous_inv_apply {g : R3 → M3} (hg : Continuous g) (hdet : ∀ x, (g x).det ≠ 0)
    (k l : Fin 3) : Continuous fun x => (g x)⁻¹ k l := by
  have h1 : Continuous fun x => (g x).det := hg.matrix_det
  have h2 : Continuous fun x => (g x).adjugate k l := hg.matrix_adjugate.matrix_elem k l
  have : (fun x => (g x)⁻¹ k l) = fun x => ((g x).det)⁻¹ * (g x).adjugate k l := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]; exact (h1.inv₀ hdet).mul h2

/-- The Christoffel symbols of a `C¹` invertible metric are continuous. -/
theorem continuous_christoffel {g : R3 → M3} (hg : ∀ a b, ContDiff ℝ 1 fun z => g z a b)
    (hdet : ∀ x, (g x).det ≠ 0) (k i j : Fin 3) : Continuous fun x => christoffel g x k i j := by
  have hd : ∀ a b (v : R3), Continuous fun x => fderiv ℝ (fun z => g z a b) x v := fun a b v =>
    ((hg a b).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : Continuous g := continuous_pi fun a => continuous_pi fun b => (hg a b).continuous
  unfold christoffel
  simp only [Fin.sum_univ_three]
  refine continuous_const.mul ?_
  have t := fun l => (continuous_inv_apply hc hdet k l).mul
    (((hd j l (EuclideanSpace.single i 1)).add (hd i l (EuclideanSpace.single j 1))).sub
      (hd i j (EuclideanSpace.single l 1)))
  exact ((t 0).add (t 1)).add (t 2)

/-- The Christoffel symbols of a `C¹` invertible metric are bounded on every closed ball. -/
theorem exists_bound_christoffel {g : R3 → M3} (hg : ∀ a b, ContDiff ℝ 1 fun z => g z a b)
    (hdet : ∀ x, (g x).det ≠ 0) (r : ℝ) :
    ∃ G, ∀ x, ‖x‖ ≤ r → ∀ k i j, |christoffel g x k i j| ≤ G := by
  let F : R3 → (Fin 3 → Fin 3 → Fin 3 → ℝ) := fun x k i j => christoffel g x k i j
  have hF : Continuous F := continuous_pi fun k => continuous_pi fun i => continuous_pi fun j =>
    continuous_christoffel hg hdet k i j
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨G, fun x hx k i j => ?_⟩
  have hxm : x ∈ Metric.closedBall (0 : R3) r := by simpa using hx
  calc |christoffel g x k i j| = ‖F x k i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖F x k i‖ := norm_le_pi_norm (F x k i) j
    _ ≤ ‖F x k‖ := norm_le_pi_norm (F x k) i
    _ ≤ ‖F x‖ := norm_le_pi_norm (F x) k
    _ ≤ G := hG x hxm

/-- **`ChrBound` from a metric.** The Christoffel symbols of a `C¹` symmetric invertible metric
satisfy `ChrBound` on every closed ball, with some `G` (not explicit). -/
theorem chrBound_christoffel {g : R3 → M3} (hg : ∀ a b, ContDiff ℝ 1 fun z => g z a b)
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ z, (g z)ᵀ = g z) (r : ℝ) :
    ∃ G, ChrBound (christoffel g) r G := by
  obtain ⟨G, hG⟩ := exists_bound_christoffel hg hdet r
  exact ⟨G, continuous_christoffel hg hdet, hG, christoffel_symm hsym⟩

/-- Small balls: for a `C¹` symmetric invertible metric there is `r₀ > 0` such that the
smallness condition holds with one `G` on every ball of radius `r ≤ r₀`. -/
theorem exists_small_ball_christoffel {g : R3 → M3} (hg : ∀ a b, ContDiff ℝ 1 fun z => g z a b)
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ z, (g z)ᵀ = g z) :
    ∃ r₀ > 0, ∃ G, ∀ r, 0 ≤ r → r ≤ r₀ → ChrBound (christoffel g) r G ∧ 432 * (G * r) ^ 2 < 1 := by
  obtain ⟨G₁, hG₁⟩ := chrBound_christoffel hg hdet hsym 1
  set G := |G₁| + 1 with hGdef
  have hGpos : 0 < G := by positivity
  refine ⟨min 1 (1 / (21 * G)), lt_min one_pos (by positivity), G, fun r hr0 hr => ?_⟩
  have hr1 : r ≤ 1 := hr.trans (min_le_left _ _)
  have hr2 : r ≤ 1 / (21 * G) := hr.trans (min_le_right _ _)
  refine ⟨⟨hG₁.cont, fun x hx k i j => (hG₁.bound x (hx.trans hr1) k i j).trans
    ((le_abs_self G₁).trans (by linarith)), hG₁.symm⟩, ?_⟩
  have h1 : G * r ≤ 1 / 21 := by
    calc G * r ≤ G * (1 / (21 * G)) := mul_le_mul_of_nonneg_left hr2 hGpos.le
      _ = 1 / 21 := by field_simp
  have h0 : 0 ≤ G * r := mul_nonneg hGpos.le hr0
  nlinarith

/-- **Curved split for a metric on small balls.** For a `C¹` symmetric invertible metric `g` there
are `r₀ > 0` and `G` such that on every `Ω` inside a ball of radius `r ≤ r₀`, every `h ∈ L²(Ω)` is
`hˢ + dˢ_g u` with `Γ = christoffel g`, `u ∈ H¹₀(Ω)` and `hˢ` `dx`-solenoidal for `dˢ_g`. -/
theorem exists_metric_curved_split {g : R3 → M3} (hg : ∀ a b, ContDiff ℝ 1 fun z => g z a b)
    (hdet : ∀ x, (g x).det ≠ 0) (hsym : ∀ z, (g z)ᵀ = g z) :
    ∃ r₀ > 0, ∃ G, ∀ r, 0 ≤ r → r ≤ r₀ → ∀ Ω : Set R3, Ω ⊆ Metric.closedBall 0 r →
      ∀ h : L2M Ω, ∃ (u : Fin 3 → R3 → ℝ) (D s : L2M Ω), (∀ i, MemH10On Ω (u i)) ∧
        (∀ i j, IsWeakPartialDerivOn Ω j (u i) (fun x => D x (i, j))) ∧
        IsDxCurvedSolenoidal Ω (christoffel g) s ∧
        (∀ᵐ x ∂(volume.restrict Ω), ofE9 (h x) = ofE9 (s x) +
          (symPart (ofE9 (D x)) - Matrix.of fun i j => ∑ k, christoffel g x k i j * u k x)) ∧
        (1 / 4 - 108 * G ^ 2 * r ^ 2) * ‖D‖ ^ 2 ≤ ‖h‖ ^ 2 := by
  obtain ⟨r₀, hr₀, G, hG⟩ := exists_small_ball_christoffel hg hdet hsym
  refine ⟨r₀, hr₀, G, fun r hr0 hr Ω hΩ h => ?_⟩
  obtain ⟨hb, hsmall⟩ := hG r hr0 hr
  exact exists_curved_solenoidal_h10_split hΩ hb hsmall h

end Metric

end MathlibExt.Analysis.Scattering.CurvedSolenoidalSplit3D
