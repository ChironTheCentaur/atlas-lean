/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordKernelReg3D
public import MathlibExt.Analysis.Scattering.CapChartTangency3D

/-!
# Regularity of the cut-off chart amplitudes (`BR-13c-V2`, the proof)

This file proves `KernelRegStatement` of `ChordKernelReg3D`: for `ρ₁` small and every slope cut,
for `h` small, the cut-off chart amplitude `cutAmp` is measurable and bounded.

## The route

Let `U` be the off-diagonal pairs `(x, y)` of `ball x₁ ρ₁` with `|slope| < S`. Off `U` the
amplitude is `0`: outside the pairs by definition, and on the pairs with `|slope| ≥ S` because the
cut `gaussCut χ` vanishes there. So `cutAmp = U.piecewise F 0`, with `U` open.

On `U` the amplitude is `ampEntry` at the launches `(z, ±V)` and `(y', ±V')`, where `z = e⁻¹ x`,
`V` is the `G`-unit image of the `g`-unit direction of `ψ(x, y)`, and `V'` is the image of the
chart velocity at time `1` divided by `|ψ|_g`. For `h < (s₀ / S)²` the chart slope of `ψ(x, y)`
is below `s₀`, so `(z, ±V)` is a small launch (`capChart_slope_small`), where `exitT` is
continuous and at least `τm`. The chord time `|ψ(x, y)|_g` is below `τm` for `ρ₁` small, so both
weight times are `≥ 0`, where `DΦ₂` is continuous and invertible and the inverse is continuous.
So `F` is continuous on `U`, and `cutAmp` is measurable.

For the bound, every argument lies in a compact set: `z, y'` in `e⁻¹` of a closed ball, `V` by
the lower bound of `g` and the derivative of `e⁻¹`, `V'` by Gronwall from the rest point
(`dist_flow_le`, `flow_zero`), and the exit time on the compact set of small launches over that
closed ball. The amplitude is continuous on a compact box holding all of them.

## Main results

* `kernelReg : KernelRegStatement`.

-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.CapChartTangency3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.ChordKernelReg3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordKernelRegProof3D

/-! ## The slope cut -/

lemma gaussCut_eq_zero {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) {l : ℝ} (hl : S ≤ |l|) :
    gaussCut χ l = 0 := by
  simp [gaussCut, hχ.zero l hl]

lemma abs_gaussCut_le_one {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) (l : ℝ) :
    |gaussCut χ l| ≤ 1 := by
  rw [gaussCut, abs_mul, Real.abs_exp]
  have h1 : Real.exp (-l ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  have h2 : |χ l| ≤ 1 := by rw [abs_of_nonneg (hχ.mem l).1]; exact (hχ.mem l).2
  calc Real.exp (-l ^ 2) * |χ l| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma continuous_gaussCut {χ : ℝ → ℝ} {S : ℝ} (hχ : SlopeCut χ S) : Continuous (gaussCut χ) := by
  have := hχ.smooth.continuous
  unfold gaussCut
  fun_prop

/-! ## The amplitude as a function of the launches -/

/-- The vector whose `i`-th coordinate is the amplitude entry: launches `a.1.1`, `a.2.1.1` with
weight times `a.1.2`, `a.2.1.2`, applied to the column `a.2.2`. -/
def ampVec (G : Form3D) (DΦ₂ : Weight) (a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3) : E3 :=
  projP G a.1.1.1 a.1.1.2
    (normAmp DΦ₂ a.1.1 a.1.2 a.2.1.1 a.2.1.2 (0, projP G a.2.1.1.1 a.2.1.1.2 a.2.2)).2

/-- Where the two weight times are `≥ 0`. -/
def ampDom : Set (((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3) :=
  (univ ×ˢ Ici 0) ×ˢ ((univ ×ˢ Ici 0) ×ˢ univ)

lemma mem_ampDom {a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3} :
    a ∈ ampDom ↔ 0 ≤ a.1.2 ∧ 0 ≤ a.2.1.2 := by
  simp [ampDom, mem_prod]

lemma ampEntry_eq (G : Form3D) (DΦ₂ : Weight) (z v y v' : E3) (τ τ' : ℝ) (i j : Fin 3) :
    ampEntry G z v y v' (normAmp DΦ₂ (z, v) τ (y, v') τ') i j =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (ampVec G DΦ₂ (((z, v), τ), ((y, v'), τ'), EuclideanSpace.single j (1 : ℝ))) := rfl

variable {G : Form3D} {DΦ₂ : Weight}

lemma continuous_projP (hG : Continuous G) :
    Continuous (fun c : E3 × E3 × E3 => projP G c.1 c.2.1 c.2.2) := by
  have hv : Continuous fun c : E3 × E3 × E3 => c.2.1 := continuous_fst.comp continuous_snd
  have hu : Continuous fun c : E3 × E3 × E3 => c.2.2 := continuous_snd.comp continuous_snd
  have hGc : Continuous fun c : E3 × E3 × E3 => G c.1 := hG.comp continuous_fst
  have hvv : Continuous fun c : E3 × E3 × E3 => G c.1 c.2.1 c.2.1 :=
    (hGc.clm_apply hv).clm_apply hv
  have huv : Continuous fun c : E3 × E3 × E3 => G c.1 c.2.2 c.2.1 :=
    (hGc.clm_apply hu).clm_apply hv
  exact (hvv.smul hu).sub ((continuous_const.mul huv).smul hv)

lemma continuousOn_inverse_weight
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hu : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) :
    ContinuousOn (fun q : (E3 × E3) × ℝ => (DΦ₂ q.1 q.2).inverse) (univ ×ˢ Ici 0) := by
  intro q hq
  obtain ⟨u, hu'⟩ := hu q.1 q.2 hq.2
  have hinv : (DΦ₂ q.1 q.2).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquiv ℝ (E3 × E3) u, ContinuousLinearMap.ext fun w => by
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply, hu']⟩
  have h : ContinuousAt ContinuousLinearMap.inverse (DΦ₂ q.1 q.2) :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt
  exact ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
    (f := fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) h (hD q hq)

lemma continuousOn_ampVec (hG : Continuous G)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hu : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) : ContinuousOn (ampVec G DΦ₂) ampDom := by
  have hP := continuous_projP hG
  have hI := continuousOn_inverse_weight hD hu
  have h1 : ContinuousOn (fun a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3 =>
      (DΦ₂ a.1.1 a.1.2).inverse) ampDom :=
    hI.comp continuous_fst.continuousOn
      (fun a ha => ⟨mem_univ _, (mem_ampDom.1 ha).1⟩)
  have h2 : ContinuousOn (fun a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3 =>
      DΦ₂ a.2.1.1 a.2.1.2) ampDom :=
    hD.comp (continuous_fst.comp continuous_snd).continuousOn
      (fun a ha => ⟨mem_univ _, (mem_ampDom.1 ha).2⟩)
  have h3 : Continuous (fun a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3 =>
      ((0 : E3), projP G a.2.1.1.1 a.2.1.1.2 a.2.2)) :=
    continuous_const.prodMk (hP.comp (by fun_prop :
      Continuous fun a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3 =>
        (a.2.1.1.1, a.2.1.1.2, a.2.2)))
  have h4 := (h1.clm_comp h2).clm_apply h3.continuousOn
  have h5 : ContinuousOn (fun a : ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3 =>
      (a.1.1.1, a.1.1.2, (((DΦ₂ a.1.1 a.1.2).inverse ∘L DΦ₂ a.2.1.1 a.2.1.2)
        ((0 : E3), projP G a.2.1.1.1 a.2.1.1.2 a.2.2)).2)) ampDom :=
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
        (continuous_snd.comp_continuousOn h4))
  exact (hP.comp_continuousOn h5).congr fun a _ => rfl

lemma exists_ampVec_bound (hG : Continuous G)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hu : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (R T₁ : ℝ) :
    ∃ M, ∀ a ∈ ampDom, ‖a.1.1‖ ≤ R → a.1.2 ≤ T₁ → ‖a.2.1.1‖ ≤ R → a.2.1.2 ≤ T₁ →
      ‖a.2.2‖ ≤ 1 → ‖ampVec G DΦ₂ a‖ ≤ M := by
  set K : Set (((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) × E3) :=
    (closedBall (0 : E3 × E3) R ×ˢ Icc 0 T₁) ×ˢ
      ((closedBall (0 : E3 × E3) R ×ˢ Icc 0 T₁) ×ˢ closedBall (0 : E3) 1) with hKdef
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).prod
    (((isCompact_closedBall _ _).prod isCompact_Icc).prod (isCompact_closedBall _ _))
  have hKD : K ⊆ ampDom := fun a ha =>
    ⟨⟨mem_univ _, ha.1.2.1⟩, ⟨mem_univ _, ha.2.1.2.1⟩, mem_univ _⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_ampVec hG hD hu).mono hKD)
  refine ⟨M, fun a ha h1 h2 h3 h4 h5 => hM a ?_⟩
  exact ⟨⟨mem_closedBall_zero_iff.2 h1, ha.1.2, h2⟩,
    ⟨mem_closedBall_zero_iff.2 h3, ha.2.1.2, h4⟩, mem_closedBall_zero_iff.2 h5⟩

/-! ## The amplitude at a chart pair -/

/-- The sign of sheet `b`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

/-- The chord time `|ψ(x, y)|_g`. -/
def launchT (g : Form3D) (ψ : E3 × E3 → E3) (q : E3 × E3) : ℝ := √(g q.1 (ψ q) (ψ q))

/-- The global launch velocity at `e⁻¹ x`. -/
def launchV (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (ψ : E3 × E3 → E3) (q : E3 × E3) :
    E3 :=
  fderiv ℝ e.symm q.1 ((launchT g ψ q)⁻¹ • ψ q)

/-- The global velocity at `e⁻¹ y`. -/
def arriveV (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (ψ : E3 × E3 → E3) (q : E3 × E3) : E3 :=
  fderiv ℝ e.symm q.2 ((launchT g ψ q)⁻¹ • (φ (q.1, ψ q) 1).2)

/-- The two launches of sheet `b` at the chart pair `q`, with their weight times. -/
def ampArg (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (ψ : E3 × E3 → E3) (exitT : E3 → E3 → ℝ) (b : Bool) (q : E3 × E3) :
    ((E3 × E3) × ℝ) × ((E3 × E3) × ℝ) :=
  (((e.symm q.1, sgn b • launchV e g ψ q), exitT (e.symm q.1) (sgn b • launchV e g ψ q)),
    ((e.symm q.2, sgn b • arriveV e g φ ψ q),
      exitT (e.symm q.1) (sgn b • launchV e g ψ q) - sgn b * launchT g ψ q))

lemma chartAmp_eq {e : OpenPartialHomeomorph E3 E3} {g : Form3D} {φ : E3 × E3 → ℝ → E3 × E3}
    {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ} (b : Bool) (i j : Fin 3) {q : E3 × E3}
    (hx : q.1 ∈ e.target) (hy : q.2 ∈ e.target) (hne : q.1 ≠ q.2) :
    chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j q =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (ampVec G DΦ₂ ((ampArg e g φ ψ exitT b q).1, (ampArg e g φ ψ exitT b q).2,
          EuclideanSpace.single j (1 : ℝ))) := by
  have hne' : e.symm q.1 ≠ e.symm q.2 := fun h => hne (by
    rw [← e.right_inv hx, ← e.right_inv hy, h])
  unfold chartAmp vecAmp
  simp only [hne', ↓reduceIte, chartChordMaps, e.right_inv hx, e.right_inv hy]
  rfl

/-! ## Pointwise facts -/

section Pointwise

variable {g : Form3D} {ψ : E3 × E3 → E3} {c : ℝ}

lemma launchT_pos (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) {q : E3 × E3}
    (hw : ψ q ≠ 0) : 0 < launchT g ψ q := by
  have h1 : 0 < c * ‖ψ q‖ ^ 2 := by have := norm_pos_iff.2 hw; positivity
  exact Real.sqrt_pos.2 (h1.trans_le (hlow _ _))

lemma sq_launchT (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) (q : E3 × E3) :
    launchT g ψ q ^ 2 = g q.1 (ψ q) (ψ q) :=
  Real.sq_sqrt ((mul_nonneg hc.le (sq_nonneg _)).trans (hlow _ _))

lemma unit_launch (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) {q : E3 × E3}
    (hw : ψ q ≠ 0) :
    g q.1 ((launchT g ψ q)⁻¹ • ψ q) ((launchT g ψ q)⁻¹ • ψ q) = 1 := by
  have ht := launchT_pos hlow hc hw
  have h2 := sq_launchT hlow hc q (ψ := ψ)
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← h2]
  field_simp

lemma norm_le_of_unit (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) {x u : E3}
    (hu : g x u u = 1) : ‖u‖ ≤ 1 + 1 / c := by
  have h1 : c * ‖u‖ ^ 2 ≤ 1 := hu ▸ hlow x u
  have h2 : ‖u‖ ^ 2 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have h3 : 0 ≤ 1 / c := by positivity
  nlinarith [norm_nonneg u]

lemma sqrt_mul_norm_le_launchT (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c)
    (q : E3 × E3) : √c * ‖ψ q‖ ≤ launchT g ψ q := by
  rw [launchT, ← Real.sqrt_sq (norm_nonneg (ψ q)), ← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_sqrt (hlow _ _)

end Pointwise

/-- **The launch is small.** A chart pair whose displacement `ψ q` has chart slope at most `s₀`
gives a `G`-unit global launch of radial slope at most `σ`, on both sheets. -/
lemma launch_mem_smallLaunches {G g : Form3D} {e : OpenPartialHomeomorph E3 E3}
    {ψ : E3 × E3 → E3} {x₀ : E3} {σ s₀ c ρs : ℝ} {U : Set E3} {q : E3 × E3}
    (hiso : ∀ y ∈ e.target, ∀ a b : E3,
      g y a b = G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b))
    (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c)
    (hslope : ∀ x ∈ ball x₀ ρs, ∀ w : E3, |inner ℝ (x + x₀) w| ≤ s₀ * ‖w‖ →
      inner ℝ (e.symm x) (fderiv ℝ e.symm x w) ^ 2 ≤
        σ ^ 2 * ‖e.symm x‖ ^ 2 * ‖fderiv ℝ e.symm x w‖ ^ 2)
    (hxs : q.1 ∈ ball x₀ ρs) (hxt : q.1 ∈ e.target) (hxU : e.symm q.1 ∈ U) (hw : ψ q ≠ 0)
    (hin : |inner ℝ (q.1 + x₀) (ψ q)| ≤ s₀ * ‖ψ q‖) (b : Bool) :
    (e.symm q.1, sgn b • launchV e g ψ q) ∈ smallLaunches G U σ := by
  have ht := launchT_pos hlow hc hw
  refine ⟨hxU, ?_, ?_⟩
  · have h1 := unit_launch hlow hc hw
    rw [hiso _ hxt] at h1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [launchV, h1]
    nlinarith [sgn_sq b]
  · have hu : |inner ℝ (q.1 + x₀) ((launchT g ψ q)⁻¹ • ψ q)| ≤
        s₀ * ‖(launchT g ψ q)⁻¹ • ψ q‖ := by
      rw [real_inner_smul_right, norm_smul, abs_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos ht]
      calc (launchT g ψ q)⁻¹ * |inner ℝ (q.1 + x₀) (ψ q)|
          ≤ (launchT g ψ q)⁻¹ * (s₀ * ‖ψ q‖) :=
            mul_le_mul_of_nonneg_left hin (by positivity)
        _ = s₀ * ((launchT g ψ q)⁻¹ * ‖ψ q‖) := by ring
    have h2 := hslope _ hxs _ hu
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, mul_pow, sgn_sq,
      one_mul]
    exact h2

/-- The launch velocity is bounded by the derivative of `e⁻¹`. -/
lemma norm_launchV_le {g : Form3D} {e : OpenPartialHomeomorph E3 E3} {ψ : E3 × E3 → E3} {c MD : ℝ}
    (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) {q : E3 × E3} (hw : ψ q ≠ 0)
    (hD : ‖fderiv ℝ e.symm q.1‖ ≤ MD) : ‖launchV e g ψ q‖ ≤ |MD| * (1 + 1 / c) := by
  have hu := norm_le_of_unit hlow hc (unit_launch hlow hc hw)
  calc ‖launchV e g ψ q‖ ≤ ‖fderiv ℝ e.symm q.1‖ * ‖(launchT g ψ q)⁻¹ • ψ q‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ |MD| * (1 + 1 / c) :=
        mul_le_mul (hD.trans (le_abs_self _)) hu (norm_nonneg _) (abs_nonneg _)

/-- The arrival velocity is bounded, given the Gronwall bound on the chart velocity. -/
lemma norm_arriveV_le {g : Form3D} {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3}
    {ψ : E3 × E3 → E3} {c MD L : ℝ} (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c)
    {q : E3 × E3} (hw : ψ q ≠ 0) (hD : ‖fderiv ℝ e.symm q.2‖ ≤ MD)
    (hv : ‖(φ (q.1, ψ q) 1).2‖ ≤ ‖ψ q‖ * Real.exp L) :
    ‖arriveV e g φ ψ q‖ ≤ |MD| * (Real.exp L / √c) := by
  have ht := launchT_pos hlow hc hw
  have hl := sqrt_mul_norm_le_launchT hlow hc q (ψ := ψ)
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have h1 : ‖(launchT g ψ q)⁻¹ • (φ (q.1, ψ q) 1).2‖ ≤ Real.exp L / √c := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht,
      mul_div_assoc', le_div_iff₀ hsc]
    calc ‖(φ (q.1, ψ q) 1).2‖ * √c ≤ ‖ψ q‖ * Real.exp L * √c :=
          mul_le_mul_of_nonneg_right hv hsc.le
      _ = Real.exp L * (√c * ‖ψ q‖) := by ring
      _ ≤ Real.exp L * launchT g ψ q := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
      _ = launchT g ψ q * Real.exp L := mul_comm _ _
  calc ‖arriveV e g φ ψ q‖ ≤ ‖fderiv ℝ e.symm q.2‖ *
        ‖(launchT g ψ q)⁻¹ • (φ (q.1, ψ q) 1).2‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ |MD| * (Real.exp L / √c) :=
        mul_le_mul (hD.trans (le_abs_self _)) h1 (norm_nonneg _) (abs_nonneg _)

/-- **Gronwall from the rest point**: the chart velocity at time `1` is at most `‖w‖ e^L`. -/
lemma norm_flow_vel_le {gm : Form3D} {W : Set E3} {CF SF : Set (E3 × E3)} {δF TF : ℝ}
    {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)} (hF : IsGeodesicFamily gm W CF SF δF TF φ P)
    {L : NNReal} (hL : LipschitzOnWith L (geodesicField gm (metricDeriv gm)) SF) {x w : E3}
    (hq : (x, w) ∈ P) (h0 : (x, (0 : E3)) ∈ P) : ‖(φ (x, w) 1).2‖ ≤ ‖w‖ * Real.exp L := by
  have h1 := hF.dist_flow_le hL hq h0 (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [hF.flow_zero h0 (hF.Icc_subset ⟨zero_le_one, le_rfl⟩), mul_one] at h1
  have h2 : dist (x, w) (x, (0 : E3)) = ‖w‖ := by simp [dist_eq_norm]
  have h3 : ‖(φ (x, w) 1).2‖ ≤ dist (φ (x, w) 1) (x, 0) := by
    rw [Prod.dist_eq, dist_eq_norm (φ (x, w) 1).2, sub_zero]
    exact le_max_right _ _
  rw [h2] at h1
  exact h3.trans h1

/-- **Continuity of the launches** at a chart pair, within any set mapped into the set where
`exitT` is continuous. -/
lemma continuousWithinAt_ampArg {e : OpenPartialHomeomorph E3 E3} {g : Form3D}
    {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ} {b : Bool}
    {U L : Set (E3 × E3)} {q : E3 × E3} {c : ℝ} (hg : Continuous g)
    (hlow : ∀ x w, c * ‖w‖ ^ 2 ≤ g x w w) (hc : 0 < c) (hw : ψ q ≠ 0) (hψ : ContinuousAt ψ q)
    (h1 : ContinuousAt e.symm q.1) (h2 : ContinuousAt e.symm q.2)
    (hd1 : ContinuousAt (fderiv ℝ e.symm) q.1) (hd2 : ContinuousAt (fderiv ℝ e.symm) q.2)
    (hφ : ContinuousAt (fun z : (E3 × E3) × ℝ => φ z.1 z.2) ((q.1, ψ q), 1))
    (hex : ContinuousWithinAt (fun r : E3 × E3 => exitT r.1 r.2) L
      (e.symm q.1, sgn b • launchV e g ψ q))
    (hmaps : MapsTo (fun r : E3 × E3 => (e.symm r.1, sgn b • launchV e g ψ r)) U L) :
    ContinuousWithinAt (ampArg e g φ ψ exitT b) U q := by
  have hgq : ContinuousAt (fun r : E3 × E3 => g r.1) q := hg.continuousAt.comp continuousAt_fst
  have hT : ContinuousAt (launchT g ψ) q := ((hgq.clm_apply hψ).clm_apply hψ).sqrt
  have hTi : ContinuousAt (fun r => (launchT g ψ r)⁻¹) q :=
    hT.inv₀ (launchT_pos hlow hc hw).ne'
  have hV : ContinuousAt (launchV e g ψ) q :=
    (hd1.comp (f := Prod.fst) continuousAt_fst).clm_apply (hTi.smul hψ)
  have hfl : ContinuousAt (fun r : E3 × E3 => (φ (r.1, ψ r) 1).2) q :=
    continuous_snd.continuousAt.comp (hφ.comp (f := fun r : E3 × E3 => ((r.1, ψ r), (1 : ℝ)))
      ((continuousAt_fst.prodMk hψ).prodMk continuousAt_const))
  have hV' : ContinuousAt (arriveV e g φ ψ) q :=
    (hd2.comp (f := Prod.snd) continuousAt_snd).clm_apply (hTi.smul hfl)
  have hL : ContinuousAt (fun r : E3 × E3 => (e.symm r.1, sgn b • launchV e g ψ r)) q :=
    (h1.comp (f := Prod.fst) continuousAt_fst).prodMk
      (ContinuousAt.smul (f := fun _ => sgn b) continuousAt_const hV)
  have hE : ContinuousWithinAt (fun r => exitT (e.symm r.1) (sgn b • launchV e g ψ r)) U q :=
    ContinuousWithinAt.comp (g := fun r : E3 × E3 => exitT r.1 r.2)
      (f := fun r : E3 × E3 => (e.symm r.1, sgn b • launchV e g ψ r)) hex
      hL.continuousWithinAt hmaps
  have hA : ContinuousAt (fun r : E3 × E3 => (e.symm r.2, sgn b • arriveV e g φ ψ r)) q :=
    (h2.comp (f := Prod.snd) continuousAt_snd).prodMk
      (ContinuousAt.smul (f := fun _ => sgn b) continuousAt_const hV')
  exact (hL.continuousWithinAt.prodMk hE).prodMk
    (hA.continuousWithinAt.prodMk (hE.sub (continuousAt_const.mul hT).continuousWithinAt))

/-! ## The proof -/

/-- **`KernelRegStatement` holds.** -/
theorem kernelReg : KernelRegStatement := by
  intro G DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ ρ₂ CJ₂ ρm τm p e g φ ψ exitT hS hA2 hσ hρJ
    hρJ₂ hJt hDc hDu hexc hρm hρmJ hτm hτ
  obtain ⟨CF, SF, P, δF, TF, hF, hρ₂, -, hsmall, -, hball, hinv⟩ := hA2
  have hc := hS.chart
  have hgood := hS.good
  have hG : Continuous G := hS.smooth.smooth.continuous
  have hg : Continuous g := hgood.smooth.continuous
  have hcg : 0 < cg := hgood.c₀_pos
  have hlow := hgood.lower
  obtain ⟨ρs, hρs, s₀, hs₀, -, hslope⟩ :=
    capChart_slope_small hc (hS.r₀_pos.trans hS.r₀_lt) hS.norm_p hgood.ρ_pos hgood.norm_x₁ hσ
  obtain ⟨ρε, hρε, hψ⟩ := hsmall 1 one_pos
  obtain ⟨Mg0, hMg0⟩ :=
    (isCompact_closedBall (e p) 1).exists_bound_of_continuousOn (f := fun x => g x)
      (Continuous.continuousOn (by exact hg))
  obtain ⟨Lf, hLf⟩ := hF.exists_lipschitz
  have hflow := contDiffOn_geodesic_flow hF.isOpen_W hF.contDiffOn_g hF.coercive
    hF.isCompact_C hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have hA1 : 1 ≤ |Mg0| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨min (min (ρm / 2) ρs) (min (min ρε (1 / 4)) (τm / (3 * (|Mg0| + 1)))),
    lt_min (lt_min (by linarith) hρs) (lt_min (lt_min hρε (by norm_num)) (by positivity)),
    (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)), ?_⟩
  rintro ρ₁ ⟨hρ₁0, hρ₁le⟩ χ Sχ hχ
  have h1m : ρ₁ ≤ ρm / 2 := hρ₁le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h1s : ρ₁ ≤ ρs := hρ₁le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h1ε : ρ₁ ≤ ρε :=
    hρ₁le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h1q : ρ₁ ≤ 1 / 4 :=
    hρ₁le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h1τ : ρ₁ ≤ τm / (3 * (|Mg0| + 1)) :=
    hρ₁le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbJ : closedBall (e p) ρ₁ ⊆ ball (e p) ρJ := closedBall_subset_ball (by linarith)
  have hbT : closedBall (e p) ρ₁ ⊆ e.target := hbJ.trans hJt
  have hbm : ball (e p) ρ₁ ⊆ ball (e p) ρm := ball_subset_ball (by linarith)
  -- bounds on the closed ball
  have hKz : IsCompact (e.symm '' closedBall (e p) ρ₁) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hbT)
  obtain ⟨Mz, hMz⟩ := hKz.isBounded.exists_norm_le
  have hfd : ContinuousOn (fderiv ℝ e.symm) e.target :=
    hc.smooth_symm.continuousOn_fderiv_of_isOpen e.open_target (by simp)
  obtain ⟨MD, hMD⟩ := (isCompact_closedBall (e p) ρ₁).exists_bound_of_continuousOn (hfd.mono hbT)
  have hGq : Continuous fun q : E3 × E3 => G q.1 q.2 q.2 :=
    ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  set KL : Set (E3 × E3) := {q | q.1 ∈ e.symm '' closedBall (e p) ρ₁ ∧ G q.1 q.2 q.2 = 1 ∧
    inner ℝ q.1 q.2 ^ 2 ≤ σ ^ 2 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 ∧ ‖q.2‖ ≤ |MD| * (1 + 1 / cg)}
    with hKLdef
  have hKLc : IsCompact KL := by
    refine (hKz.prod (isCompact_closedBall (0 : E3) (|MD| * (1 + 1 / cg)))).of_isClosed_subset
      ?_ (fun q hq => ⟨hq.1, mem_closedBall_zero_iff.2 hq.2.2.2⟩)
    exact (hKz.isClosed.preimage continuous_fst).inter ((isClosed_eq hGq continuous_const).inter
      ((isClosed_le (f := fun q : E3 × E3 => inner ℝ q.1 q.2 ^ 2)
        (g := fun q : E3 × E3 => σ ^ 2 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun q : E3 × E3 => ‖q.2‖) (by fun_prop) continuous_const)))
  have hKLs : KL ⊆ smallLaunches G (e.symm '' ball (e p) ρJ) σ :=
    fun q hq => ⟨image_mono hbJ hq.1, hq.2.1, hq.2.2.1⟩
  obtain ⟨Mτ, hMτ⟩ := hKLc.exists_bound_of_continuousOn (hexc.mono hKLs)
  obtain ⟨Mamp, hMamp⟩ := exists_ampVec_bound hG hDc hDu
    (|Mz| + |MD| * (1 + 1 / cg) + |MD| * (Real.exp Lf / √cg)) (|Mτ| + τm)
  refine ⟨(s₀ / Sχ) ^ 2, by have := hχ.pos; positivity, max Mamp 0, ?_⟩
  intro h hh b i j
  obtain ⟨hh0, hh1⟩ := hh
  have hSχ := hχ.pos
  have hsh : Sχ * √h < s₀ := by
    have h2 : √h < s₀ / Sχ := by
      rw [show s₀ / Sχ = √((s₀ / Sχ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_lt_sqrt hh0.le hh1
    rwa [lt_div_iff₀ hSχ, mul_comm] at h2
  have hxε : ball (e p) ρ₁ ⊆ ball (e p) ρε := ball_subset_ball h1ε
  have hxs : ball (e p) ρ₁ ⊆ ball (e p) ρs := ball_subset_ball h1s
  have hxT : ball (e p) ρ₁ ⊆ e.target := ball_subset_closedBall.trans hbT
  have hx2 : ball (e p) ρ₁ ⊆ ball (e p) ρ₂ := ball_subset_ball (by linarith)
  have hx1 : ball (e p) ρ₁ ⊆ closedBall (e p) 1 := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))
  -- the displacement on pairs of the ball
  have hd : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρ₁ → q.2 ∈ ball (e p) ρ₁ →
      ‖q.2 - q.1‖ < 2 * ρ₁ := by
    intro q hq1 hq2
    rw [← dist_eq_norm]
    have := dist_triangle_right q.2 q.1 (e p)
    rw [mem_ball] at hq1 hq2
    linarith
  have hψne : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρ₁ → q.2 ∈ ball (e p) ρ₁ → q.1 ≠ q.2 →
      ψ q ≠ 0 := by
    intro q hq1 hq2 hne hw
    have h1 := (hψ q (hxε hq1) (hxε hq2)).2.1
    rw [hw, zero_sub, norm_neg, one_mul] at h1
    have h2 := hd q hq1 hq2
    have h3 : 0 < ‖q.2 - q.1‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    nlinarith
  have hψle : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρ₁ → q.2 ∈ ball (e p) ρ₁ → ‖ψ q‖ ≤ 3 * ρ₁ := by
    intro q hq1 hq2
    have h1 := (hψ q (hxε hq1) (hxε hq2)).2.1
    have h2 := hd q hq1 hq2
    have h3 : ‖ψ q‖ ≤ ‖q.2 - q.1‖ + ‖ψ q - (q.2 - q.1)‖ := norm_le_insert' _ _
    nlinarith [norm_nonneg (q.2 - q.1)]
  have htle : ∀ q : E3 × E3, q.1 ∈ ball (e p) ρ₁ → q.2 ∈ ball (e p) ρ₁ →
      launchT g ψ q ≤ τm := by
    intro q hq1 hq2
    have hgx : ‖g q.1‖ ≤ Mg0 := hMg0 _ (hx1 hq1)
    have hp := hψle q hq1 hq2
    have h1 : g q.1 (ψ q) (ψ q) ≤ (|Mg0| + 1) * (3 * ρ₁) ^ 2 := by
      calc g q.1 (ψ q) (ψ q) ≤ ‖g q.1 (ψ q) (ψ q)‖ := le_abs_self _
        _ ≤ ‖g q.1‖ * ‖ψ q‖ * ‖ψ q‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ (|Mg0| + 1) * (3 * ρ₁) * (3 * ρ₁) := by
          have : ‖g q.1‖ ≤ |Mg0| + 1 := by linarith [le_abs_self Mg0]
          gcongr
        _ = (|Mg0| + 1) * (3 * ρ₁) ^ 2 := by ring
    have h2 : 3 * ρ₁ * (|Mg0| + 1) ≤ τm := by
      rwa [le_div_iff₀ (by positivity), ← mul_assoc, mul_comm ρ₁ 3] at h1τ
    have h3 : (|Mg0| + 1) * (3 * ρ₁) ^ 2 ≤ τm ^ 2 := by
      have h4 : (|Mg0| + 1) * (3 * ρ₁) ^ 2 ≤ (3 * ρ₁ * (|Mg0| + 1)) ^ 2 := by
        nlinarith [sq_nonneg (3 * ρ₁)]
      exact h4.trans (pow_le_pow_left₀ (by positivity) h2 2)
    rw [launchT, ← Real.sqrt_sq hτm.le]
    exact Real.sqrt_le_sqrt (h1.trans h3)
  -- the pairs where the cut does not vanish
  set U : Set (E3 × E3) := {q | (q.1 ∈ ball (e p) ρ₁ ∧ q.2 ∈ ball (e p) ρ₁ ∧ q.1 ≠ q.2) ∧
    |ThinCapDefs3D.slope (e p) 1 h q.1 (ψ q)| < Sχ} with hUdef
  have hin : ∀ q ∈ U, |inner ℝ (q.1 + e p) (ψ q)| ≤ s₀ * ‖ψ q‖ := by
    intro q hq
    have hw := hψne q hq.1.1 hq.1.2.1 hq.1.2.2
    have hpos : 0 < ‖ψ q‖ * √h := mul_pos (norm_pos_iff.2 hw) (Real.sqrt_pos.2 hh0)
    have h1 := hq.2
    rw [ThinCapDefs3D.slope, one_smul, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at h1
    nlinarith [norm_nonneg (ψ q)]
  have hLU : ∀ q ∈ U, (e.symm q.1, sgn b • launchV e g ψ q) ∈
      smallLaunches G (e.symm '' ball (e p) ρ₁) σ := fun q hq =>
    launch_mem_smallLaunches hc.isometry hlow hcg hslope (hxs hq.1.1) (hxT hq.1.1)
      (mem_image_of_mem _ hq.1.1) (hψne q hq.1.1 hq.1.2.1 hq.1.2.2) (hin q hq) b
  have hmono : ∀ {V V' : Set E3}, V ⊆ V' → smallLaunches G V σ ⊆ smallLaunches G V' σ :=
    fun hV _ hq => ⟨hV hq.1, hq.2.1, hq.2.2⟩
  have hLJ : ∀ q ∈ U, (e.symm q.1, sgn b • launchV e g ψ q) ∈
      smallLaunches G (e.symm '' ball (e p) ρJ) σ := fun q hq =>
    hmono (image_mono (ball_subset_closedBall.trans hbJ)) (hLU q hq)
  have hτq : ∀ q ∈ U, τm ≤ exitT (e.symm q.1) (sgn b • launchV e g ψ q) := fun q hq =>
    hτ _ (hmono (image_mono hbm) (hLU q hq))
  have hVq : ∀ q ∈ U, ‖sgn b • launchV e g ψ q‖ ≤ |MD| * (1 + 1 / cg) := by
    intro q hq
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
    exact norm_launchV_le hlow hcg (hψne q hq.1.1 hq.1.2.1 hq.1.2.2)
      (hMD _ (ball_subset_closedBall hq.1.1))
  have hMτq : ∀ q ∈ U, |exitT (e.symm q.1) (sgn b • launchV e g ψ q)| ≤ Mτ := fun q hq =>
    hMτ _ ⟨image_mono ball_subset_closedBall (hLU q hq).1, (hLU q hq).2.1, (hLU q hq).2.2,
      hVq q hq⟩
  have hV'q : ∀ q ∈ U, ‖sgn b • arriveV e g φ ψ q‖ ≤ |MD| * (Real.exp Lf / √cg) := by
    intro q hq
    rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
    have hP := (hinv q.1 (hx2 hq.1.1) q.2 (hx2 hq.1.2.1)).1
    have hP0 := (hball q.1 (hx2 hq.1.1) 0 (mem_ball_self hρ₂)).1
    exact norm_arriveV_le hlow hcg (hψne q hq.1.1 hq.1.2.1 hq.1.2.2)
      (hMD _ (ball_subset_closedBall hq.1.2.1)) (norm_flow_vel_le hF hLf hP hP0)
  have hst : ∀ q ∈ U, |sgn b * launchT g ψ q| ≤ τm := by
    intro q hq
    rw [abs_mul, abs_sgn, one_mul, abs_of_pos (launchT_pos hlow hcg
      (hψne q hq.1.1 hq.1.2.1 hq.1.2.2))]
    exact htle q hq.1.1 hq.1.2.1
  have hdom : ∀ q ∈ U, ((ampArg e g φ ψ exitT b q).1, (ampArg e g φ ψ exitT b q).2,
      EuclideanSpace.single j (1 : ℝ)) ∈ ampDom := by
    intro q hq
    refine mem_ampDom.2 ⟨(hτm.trans_le (hτq q hq)).le, ?_⟩
    have := hτq q hq
    have := neg_abs_le (sgn b * launchT g ψ q)
    have := hst q hq
    change 0 ≤ exitT (e.symm q.1) (sgn b • launchV e g ψ q) - sgn b * launchT g ψ q
    linarith [le_abs_self (sgn b * launchT g ψ q)]
  have hnorm : ∀ q ∈ U, ‖ampVec G DΦ₂ ((ampArg e g φ ψ exitT b q).1,
      (ampArg e g φ ψ exitT b q).2, EuclideanSpace.single j (1 : ℝ))‖ ≤ Mamp := by
    intro q hq
    have hz1 : ‖e.symm q.1‖ ≤ Mz := hMz _ (mem_image_of_mem _ (ball_subset_closedBall hq.1.1))
    have hz2 : ‖e.symm q.2‖ ≤ Mz := hMz _ (mem_image_of_mem _ (ball_subset_closedBall hq.1.2.1))
    have hn1 : 0 ≤ |MD| * (1 + 1 / cg) := by positivity
    have hn2 : 0 ≤ |MD| * (Real.exp Lf / √cg) := by positivity
    have hMτ' := hMτq q hq
    have hst' := hst q hq
    refine hMamp _ (hdom q hq) ?_ ?_ ?_ ?_ ?_
    · refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · change ‖e.symm q.1‖ ≤ _
        linarith [le_abs_self Mz]
      · change ‖sgn b • launchV e g ψ q‖ ≤ _
        linarith [hVq q hq, abs_nonneg Mz]
    · change exitT (e.symm q.1) (sgn b • launchV e g ψ q) ≤ _
      linarith [le_abs_self (exitT (e.symm q.1) (sgn b • launchV e g ψ q)), le_abs_self Mτ]
    · refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · change ‖e.symm q.2‖ ≤ _
        linarith [le_abs_self Mz]
      · change ‖sgn b • arriveV e g φ ψ q‖ ≤ _
        linarith [hV'q q hq, abs_nonneg Mz]
    · change exitT (e.symm q.1) (sgn b • launchV e g ψ q) - sgn b * launchT g ψ q ≤ _
      linarith [le_abs_self (exitT (e.symm q.1) (sgn b • launchV e g ψ q)), le_abs_self Mτ,
        neg_abs_le (sgn b * launchT g ψ q)]
    · rw [PiLp.norm_single, norm_one]
  -- `cutAmp` is the cut-off amplitude on `U` and `0` off it
  classical
  set F : E3 × E3 → ℝ := fun q => gaussCut χ (ThinCapDefs3D.slope (e p) 1 h q.1 (ψ q)) *
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ampVec G DΦ₂ ((ampArg e g φ ψ exitT b q).1,
      (ampArg e g φ ψ exitT b q).2, EuclideanSpace.single j (1 : ℝ))) with hFdef
  have hcut : cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h b i j = U.piecewise F (fun _ => 0) := by
    funext q
    by_cases hq : q ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hq, cutAmp, ite_eq_left_of_eq_true _ _ (eq_true hq.1),
        chartAmp_eq b i j (hxT hq.1.1) (hxT hq.1.2.1) hq.1.2.2]
    · rw [piecewise_eq_of_notMem _ _ _ hq]
      by_cases h0 : q.1 ∈ ball (e p) ρ₁ ∧ q.2 ∈ ball (e p) ρ₁ ∧ q.1 ≠ q.2
      · have h5 : Sχ ≤ |ThinCapDefs3D.slope (e p) 1 h q.1 (ψ q)| := not_lt.1 fun h' => hq ⟨h0, h'⟩
        rw [cutAmp, ite_eq_left_of_eq_true _ _ (eq_true h0), gaussCut_eq_zero hχ h5, zero_mul]
      · exact cutAmp_of_not h0
  -- continuity on `U`
  have hψc : ∀ q ∈ U, ContinuousAt ψ q := fun q hq =>
    (hψ q (hxε hq.1.1) (hxε hq.1.2.1)).1.continuousAt
  have hslc : ∀ q : E3 × E3, ContinuousAt ψ q → ψ q ≠ 0 →
      ContinuousAt (fun r : E3 × E3 => ThinCapDefs3D.slope (e p) 1 h r.1 (ψ r)) q := by
    intro q hψq hw
    unfold ThinCapDefs3D.slope
    exact ((continuousAt_fst.add continuousAt_const).inner hψq).div
      (hψq.norm.mul continuousAt_const)
      (mul_ne_zero (norm_ne_zero_iff.2 hw) (Real.sqrt_pos.2 hh0).ne')
  have hFc : ContinuousOn F U := by
    intro q hq
    have hw := hψne q hq.1.1 hq.1.2.1 hq.1.2.2
    have hPq := (hinv q.1 (hx2 hq.1.1) q.2 (hx2 hq.1.2.1)).1
    have hφq : ContinuousAt (fun z : (E3 × E3) × ℝ => φ z.1 z.2) ((q.1, ψ q), 1) :=
      hflow.continuousOn.continuousAt ((hF.isOpen_P.prod isOpen_Ioo).mem_nhds
        ⟨hPq, hF.Icc_subset ⟨zero_le_one, le_rfl⟩⟩)
    have harg := continuousWithinAt_ampArg (b := b) (U := U) hg hlow hcg hw (hψc q hq)
      (e.continuousAt_symm (hxT hq.1.1)) (e.continuousAt_symm (hxT hq.1.2.1))
      (hfd.continuousAt (e.open_target.mem_nhds (hxT hq.1.1)))
      (hfd.continuousAt (e.open_target.mem_nhds (hxT hq.1.2.1))) hφq
      (hexc _ (hLJ q hq)) (fun r hr => hLJ r hr) (exitT := exitT)
    have hamp : ContinuousWithinAt (fun r => ampVec G DΦ₂ ((ampArg e g φ ψ exitT b r).1,
        (ampArg e g φ ψ exitT b r).2, EuclideanSpace.single j (1 : ℝ))) U q :=
      ContinuousWithinAt.comp (g := ampVec G DΦ₂)
        (f := fun r => ((ampArg e g φ ψ exitT b r).1, (ampArg e g φ ψ exitT b r).2,
          EuclideanSpace.single j (1 : ℝ)))
        (continuousOn_ampVec hG hDc hDu _ (hdom q hq))
        (harg.fst.prodMk (harg.snd.prodMk continuousWithinAt_const)) (fun r hr => hdom r hr)
    exact (((continuous_gaussCut hχ).continuousAt.comp
      (hslc q (hψc q hq) hw)).continuousWithinAt).mul (continuousWithinAt_const.inner hamp)
  have hUo : IsOpen U := by
    have hV0 : IsOpen {q : E3 × E3 | q.1 ∈ ball (e p) ρ₁ ∧ q.2 ∈ ball (e p) ρ₁ ∧ q.1 ≠ q.2} :=
      (isOpen_ball.preimage continuous_fst).inter ((isOpen_ball.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have hsl : ContinuousOn (fun r : E3 × E3 => ThinCapDefs3D.slope (e p) 1 h r.1 (ψ r))
        {q : E3 × E3 | q.1 ∈ ball (e p) ρ₁ ∧ q.2 ∈ ball (e p) ρ₁ ∧ q.1 ≠ q.2} := fun q hq =>
      (hslc q (hψ q (hxε hq.1) (hxε hq.2.1)).1.continuousAt
        (hψne q hq.1 hq.2.1 hq.2.2)).continuousWithinAt
    exact hsl.isOpen_inter_preimage hV0 (isOpen_lt continuous_abs continuous_const)
  refine ⟨?_, fun q => ?_⟩
  · rw [hcut]
    exact hFc.measurable_piecewise continuousOn_const hUo.measurableSet
  · rw [hcut]
    by_cases hq : q ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hq, hFdef]
      calc |gaussCut χ (ThinCapDefs3D.slope (e p) 1 h q.1 (ψ q)) *
            inner ℝ (EuclideanSpace.single i (1 : ℝ)) (ampVec G DΦ₂
              ((ampArg e g φ ψ exitT b q).1, (ampArg e g φ ψ exitT b q).2,
                EuclideanSpace.single j (1 : ℝ)))|
          ≤ 1 * (‖EuclideanSpace.single i (1 : ℝ)‖ * ‖ampVec G DΦ₂
            ((ampArg e g φ ψ exitT b q).1, (ampArg e g φ ψ exitT b q).2,
              EuclideanSpace.single j (1 : ℝ))‖) := by
            rw [abs_mul]
            exact mul_le_mul (abs_gaussCut_le_one hχ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one
        _ ≤ max Mamp 0 := by
            rw [PiLp.norm_single, norm_one, one_mul, one_mul]
            exact (hnorm q hq).trans (le_max_left _ _)
    · rw [piecewise_eq_of_notMem _ _ _ hq, abs_zero]
      exact le_max_right _ _

end MathlibExt.Analysis.Scattering.ChordKernelRegProof3D
