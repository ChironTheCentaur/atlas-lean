/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttW3D

/-!
# The connection weight of the shell (BR-13n, `connW`)

For a `C³` metric `G` with the collar bounds and the convexity condition `3MR/(2c₀) < 1` on the
shell `r₀ ≤ ‖x‖ ≤ R`, and a `C³` connection `A : E3 → E3 →L (ℝᴺ →L ℝᴺ)`, linear in the direction,
`connW : ConnWStatement` gives a matrix weight `W`, `C²` and invertible on all of `E3 × E3` (so it
meets the product form of `IsShellWeight` with `V = E3`), with
`d/dt W(γ t, γ' t) = W(γ t, γ' t) ∘ A(γ t, γ' t)` (within `[a, b]`) along every unit shell chord
`γ : [a, b]` with both ends on `S_R`. The statement is the one agreed with the attenuated-shell
plan: `A` on the right (so `W = K Φ` with a constant left factor), the cut-off in `A`'s support
(so `W` is invertible everywhere), and `W` a unit at every chord time.

## The route

`W(p) = U(p, τ(p))`, where `U(p, ·)` solves the matrix transport `U' = -A U`, `U(p, 0) = 1`, along
the modified spray of `attW` (#1663, `ThinCapAttW3D`), and `τ = ψ · crossT` is the time to the
surface `⟪x, v⟫ = 0`, cut off by the smooth Urysohn function `ψ` of `attW` (`1` on the chord
states, supported in the crossing states).

* `connField`: the field `(X, -χ(U) A'(p) U)` on `(E3 × E3) × (ℝᴺ →L ℝᴺ)`, with
  `A' = cutBump · A` (compact support) and a clip `χ` in the matrix coordinate (a bump, `1` on a
  ball). It is `C²` with compact support in the added coordinate, so globally Lipschitz, and its
  two-sided flow (#1634's `twoFlow`, `contDiff_twoFlow`) is `C²` in `(state, time)`. The clip is
  what makes the linear equation globally Lipschitz; it is `1` on the part of the flow that the
  chords use, by Grönwall (`norm_connU_le`): `‖U(p, s)‖ ≤ ‖1‖ e^{K₀ |s|}` and chords are at most
  `chordLen` long.
* `isUnit_connU`: along every orbit `U(p, ·)` solves a linear equation `Y' = B Y`, so it has a left
  inverse (`exists_left_inv`: solve `V' = -V B`, the product is constant), hence it is a unit in
  finite dimension (`isUnit_of_mul_eq_one`). This holds at EVERY state, with no estimate.
* Along a chord with crossing time `t₀`, `τ(γ t, γ' t) = t₀ - t`, and the cocycle
  `U(p_t, t₀ - t) · U(p_{t₀}, t - t₀) = 1` holds by Grönwall uniqueness for the difference
  (`norm_le_of_linear` with zero start). So `W(p_t)` is the inverse of `V(t) = U(p_{t₀}, t - t₀)`,
  which solves `V' = -A V`, and Mathlib's derivative of `Ring.inverse` gives
  `W' = -V⁻¹ V' V⁻¹ = W A`.

## References

No mathematical novelty is claimed: `W` is the fundamental solution of the transport equation
`X W = W A` along the geodesic flow, the standard reduction of the transform with a connection to
one with a matrix weight, as in

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707–1750.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal ContDiff InnerProductSpace Manifold

set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ThinCapConnW3D

open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.ChordFlowWeightC2Dependence3D
open MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D
open MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D
open MathlibExt.Analysis.Scattering.ChordTransversalExit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapAttW3D
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-! ## The statement -/

/-- **ConnW.** For a `C³` metric with the collar bounds and `3MR/(2c₀) < 1` on the shell, and a
`C³` connection `A : E3 → E3 →L (ℝᴺ →L ℝᴺ)` (linear in the direction), there is a weight `W`
of the shell with `d/dt W(γ t, γ' t) = W(γ t, γ' t) ∘ A(γ t, γ' t)` along every unit shell chord
with both ends on `S_R`, invertible at every chord time. -/
def ConnWStatement : Prop :=
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (A : E3 → E3 →L[ℝ] (Vec N →L[ℝ] Vec N)),
    SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M → 3 / (2 * c₀) * M * R < 1 →
    ContDiff ℝ 3 A →
    ∃ W : MWeight N, IsShellWeight W r₀ R ∧
      ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
        ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
        ‖γ a‖ = R → ‖γ b‖ = R → ∀ t ∈ Icc a b,
          IsUnit (W (γ t) (γ' t)) ∧
          HasDerivWithinAt (fun s => W (γ s) (γ' s))
            (W (γ t) (γ' t) ∘L A (γ t) (γ' t)) (Icc a b) t

/-! ## Linear equations `Y' = B Y` in a Banach algebra -/

section Linear

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
/-- **Grönwall, forwards**: a solution of `Y' = B Y` with `‖B‖ ≤ K` grows at most like
`e^{K s}`. -/
theorem norm_le_of_linear_fwd {B Y : ℝ → 𝔸} {K c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ s ∈ Icc 0 c, ‖B s‖ ≤ K) (hY : ∀ s ∈ Icc 0 c, HasDerivAt Y (B s * Y s) s) :
    ‖Y c‖ ≤ ‖Y 0‖ * rexp (K * c) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := Y) (f' := fun s => B s * Y s)
    (δ := ‖Y 0‖) (K := K) (ε := 0) (a := 0) (b := c)
    (fun s hs => (hY s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hY s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
    (fun s hs => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)))
    c ⟨hc, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at h

omit [CompleteSpace 𝔸] in
/-- **Grönwall, both ways**: `‖Y c‖ ≤ ‖Y 0‖ e^{K |c|}`. -/
theorem norm_le_of_linear {B Y : ℝ → 𝔸} {K c : ℝ}
    (hK : ∀ s ∈ uIcc 0 c, ‖B s‖ ≤ K) (hY : ∀ s ∈ uIcc 0 c, HasDerivAt Y (B s * Y s) s) :
    ‖Y c‖ ≤ ‖Y 0‖ * rexp (K * |c|) := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    rw [uIcc_of_le hc] at hK hY
    exact norm_le_of_linear_fwd hc hK hY
  · rw [uIcc_of_ge hc] at hK hY
    have hm : ∀ s ∈ Icc 0 (-c), -s ∈ Icc c 0 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := norm_le_of_linear_fwd (B := fun s => -B (-s)) (Y := fun s => Y (-s)) (K := K)
      (c := -c) (by linarith) (fun s hs => by rw [norm_neg]; exact hK _ (hm s hs))
      (fun s hs => by
        have h1 := (hY (-s) (hm s hs)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def, neg_mul] using h1)
    simpa [abs_of_nonpos hc] using h

/-- A solution of `Y' = B Y` on `[0, c]` has a left inverse up to `Y 0`. -/
theorem exists_left_inv_fwd {B Y : ℝ → 𝔸} (hB : Continuous B) {K : ℝ} (hK : ∀ s, ‖B s‖ ≤ K)
    (hY : ∀ s, HasDerivAt Y (B s * Y s) s) {c : ℝ} (hc : 0 ≤ c) :
    ∃ V : 𝔸, V * Y c = Y 0 := by
  set m := (ContinuousLinearMap.mul ℝ 𝔸).flip
  set Bm : ℝ → 𝔸 →L[ℝ] 𝔸 := fun s => -m (B s)
  have hBm : Continuous Bm := (m.continuous.comp hB).neg
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hBmK : ∀ s, ‖Bm s‖ ≤ ‖m‖ * K := fun s => by
    simp only [Bm, norm_neg]
    exact (m.le_opNorm _).trans (by gcongr; exact hK s)
  obtain ⟨α, hα0, hα⟩ := exists_linear_sol hBm (by positivity) hBmK hc (1 : 𝔸)
  have hd : ∀ s ∈ Icc 0 c, HasDerivWithinAt (fun s => α s * Y s) 0 (Icc 0 c) s := by
    intro s hs
    have h1 := (hα s hs).mul (hY s).hasDerivWithinAt
    convert h1 using 1
    simp [Bm, m, mul_assoc]
  have hcont : ContinuousOn (fun s => α s * Y s) (Icc 0 c) := fun s hs =>
    (hd s hs).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont (fun s hs =>
    (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) c ⟨hc, le_rfl⟩
  refine ⟨α c, ?_⟩
  simpa [hα0] using hconst

/-- A solution of `Y' = B Y` on all of `ℝ` has, at every time, a left inverse up to `Y 0`. -/
theorem exists_left_inv {B Y : ℝ → 𝔸} (hB : Continuous B) {K : ℝ} (hK : ∀ s, ‖B s‖ ≤ K)
    (hY : ∀ s, HasDerivAt Y (B s * Y s) s) (c : ℝ) : ∃ V : 𝔸, V * Y c = Y 0 := by
  rcases le_total 0 c with hc | hc
  · exact exists_left_inv_fwd hB hK hY hc
  · have h := exists_left_inv_fwd (B := fun s => -B (-s)) (Y := fun s => Y (-s))
      (hB.comp continuous_neg).neg (fun s => by rw [norm_neg]; exact hK _)
      (fun s => by
        have h1 := (hY (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def, neg_mul] using h1) (c := -c) (by linarith)
    simpa using h

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
lemma ring_inverse_eq {a b : 𝔸} (hb : IsUnit b) (h : a * b = 1) : Ring.inverse b = a := by
  obtain ⟨u, rfl⟩ := hb
  rw [Ring.inverse_unit]
  rw [← one_mul (↑u⁻¹ : 𝔸), ← h, mul_assoc, Units.mul_inv, mul_one]

end Linear

/-- In finite dimension a left inverse is an inverse. -/
theorem isUnit_of_mul_eq_one {N : ℕ} {f g : Vec N →L[ℝ] Vec N} (h : g * f = 1) : IsUnit f := by
  have h1 : (g : Vec N →ₗ[ℝ] Vec N) ∘ₗ (f : Vec N →ₗ[ℝ] Vec N) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun T : Vec N →L[ℝ] Vec N => T x) h
  have h2 := (LinearMap.comp_eq_id_comm ℝ (Vec N)).1 h1
  have h3 : f * g = 1 := by
    ext1 x
    exact LinearMap.congr_fun h2 x
  exact ⟨⟨f, g, h3, h⟩, rfl⟩

/-! ## The transport along the modified spray -/

section Conn

/-- The matrices `ℝᴺ →L ℝᴺ`. -/
abbrev Mat (N : ℕ) : Type := Vec N →L[ℝ] Vec N

instance instFiniteDimensionalMat (N : ℕ) : FiniteDimensional ℝ (Mat N) := by
  unfold Mat; infer_instance

instance instCompleteSpaceMat (N : ℕ) : CompleteSpace (Mat N) :=
  FiniteDimensional.completeSpace ℝ (Mat N)

instance instCompleteSpaceState (N : ℕ) : CompleteSpace ((E3 × E3) × Mat N) := inferInstance

instance instFiniteDimensionalState (N : ℕ) : FiniteDimensional ℝ ((E3 × E3) × Mat N) :=
  inferInstance

variable {N : ℕ}

/-- The flow of `connField` carries `U' = -χ(U) A'(p) U` along the flow of `X`; `χ` clips `U`
so that the field is globally Lipschitz. -/
def connField (X : E3 × E3 → E3 × E3) (A' : E3 × E3 → Mat N) (χ : Mat N → ℝ)
    (z : (E3 × E3) × Mat N) : (E3 × E3) × Mat N :=
  (X z.1, -(χ z.2 • (A' z.1 * z.2)))

variable {X : E3 × E3 → E3 × E3} {A' : E3 × E3 → Mat N} {χ : Mat N → ℝ} {K K' : ℝ≥0}

theorem exists_lipschitz_connField (hX : LipschitzWith K X) (hA : ContDiff ℝ 1 A')
    (hAc : HasCompactSupport A') (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    ∃ Kc, LipschitzWith Kc (connField X A' χ) := by
  have hc : HasCompactSupport (fun z : (E3 × E3) × Mat N => -(χ z.2 • (A' z.1 * z.2))) := by
    refine HasCompactSupport.intro (hAc.isCompact.prod hχc.isCompact) fun z hz => ?_
    simp only [mem_prod, not_and_or] at hz
    rcases hz with h | h
    · have h0 : A' z.1 = 0 := Function.notMem_support.1 fun hs => h (subset_tsupport _ hs)
      simp [h0]
    · have h0 : χ z.2 = 0 := Function.notMem_support.1 fun hs => h (subset_tsupport _ hs)
      simp [h0]
  have hd : ContDiff ℝ 1 (fun z : (E3 × E3) × Mat N => -(χ z.2 • (A' z.1 * z.2))) :=
    ((hχ.comp contDiff_snd).smul ((hA.comp contDiff_fst).mul contDiff_snd)).neg
  obtain ⟨C2, hC2⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  exact ⟨_, (hX.comp LipschitzWith.prod_fst).prodMk hC2⟩

theorem contDiff_connField (hX : ContDiff ℝ 2 X) (hA : ContDiff ℝ 2 A') (hχ : ContDiff ℝ 2 χ) :
    ContDiff ℝ 2 (connField X A' χ) :=
  (hX.comp contDiff_fst).prodMk
    ((hχ.comp contDiff_snd).smul ((hA.comp contDiff_fst).mul contDiff_snd)).neg

variable (hX : LipschitzWith K X) (hY : LipschitzWith K' fun p => -X p) {Kc Kc' : ℝ≥0}
  (hXc : LipschitzWith Kc (connField X A' χ))
  (hYc : LipschitzWith Kc' fun z => -connField X A' χ z)

include hX hY in
/-- The matrix coordinate solves `U' = B U` with `B = -χ(U) A'(Φ)`. -/
theorem hasDerivAt_connU (p : E3 × E3) (U₀ : Mat N) (s : ℝ) :
    HasDerivAt (fun s => (twoFlow hXc hYc (p, U₀) s).2)
      (-(χ (twoFlow hXc hYc (p, U₀) s).2 • A' (twoFlow hX hY p s)) *
        (twoFlow hXc hYc (p, U₀) s).2) s := by
  have hfst := twoFlow_fst_of_fst hX hY hXc hYc (fun z => rfl)
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := twoFlow hXc hYc (p, U₀) s)).comp_hasDerivAt s
    (hasDerivAt_twoFlow hXc hYc (p, U₀) s)
  simp only [ContinuousLinearMap.coe_snd', connField] at h
  rw [hfst] at h
  convert h using 1
  all_goals rfl

lemma norm_coeff_le {K₀ : ℝ} (hK₀ : ∀ q, ‖A' q‖ ≤ K₀) (hχ0 : ∀ m, 0 ≤ χ m)
    (hχ1 : ∀ m, χ m ≤ 1) (m : Mat N) (q : E3 × E3) : ‖-(χ m • A' q)‖ ≤ K₀ := by
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ0 m)]
  have h0 : 0 ≤ ‖A' q‖ := norm_nonneg _
  nlinarith [hK₀ q, hχ1 m]

include hX hY in
/-- **The matrix coordinate is invertible**, at every state and time. -/
theorem isUnit_connU (hA : Continuous A') {K₀ : ℝ} (hK₀ : ∀ q, ‖A' q‖ ≤ K₀) (hχ : Continuous χ)
    (hχ0 : ∀ m, 0 ≤ χ m) (hχ1 : ∀ m, χ m ≤ 1) (p : E3 × E3) (s : ℝ) :
    IsUnit (twoFlow hXc hYc (p, 1) s).2 := by
  have hUc : Continuous fun s => (twoFlow hXc hYc (p, 1) s).2 :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_connU hX hY hXc hYc p 1 s).continuousAt
  have hΦc : Continuous fun s => twoFlow hX hY p s :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_twoFlow hX hY p s).continuousAt
  obtain ⟨V, hV⟩ := exists_left_inv (B := fun s => -(χ (twoFlow hXc hYc (p, 1) s).2 •
      A' (twoFlow hX hY p s))) ((hχ.comp hUc).smul (hA.comp hΦc)).neg
    (fun s => norm_coeff_le hK₀ hχ0 hχ1 _ _) (hasDerivAt_connU hX hY hXc hYc p 1) s
  rw [twoFlow_zero] at hV
  exact isUnit_of_mul_eq_one hV

include hX hY in
/-- **Grönwall for the matrix coordinate.** -/
theorem norm_connU_le {K₀ : ℝ} (hK₀ : ∀ q, ‖A' q‖ ≤ K₀) (hχ0 : ∀ m, 0 ≤ χ m)
    (hχ1 : ∀ m, χ m ≤ 1) (p : E3 × E3) (s : ℝ) :
    ‖(twoFlow hXc hYc (p, 1) s).2‖ ≤ ‖(1 : Mat N)‖ * rexp (K₀ * |s|) := by
  have h := norm_le_of_linear (B := fun s => -(χ (twoFlow hXc hYc (p, 1) s).2 •
      A' (twoFlow hX hY p s))) (c := s) (fun u _ => norm_coeff_le hK₀ hχ0 hχ1 _ _)
    (fun u _ => hasDerivAt_connU hX hY hXc hYc p 1 u)
  rwa [twoFlow_zero] at h

end Conn

/-! ## The weight -/

/-- **`connW`.** `W(p) = U(p, ψ(p) σ(p))`, where `U(p, ·)` is the matrix transport
`U' = -A U`, `U(p, 0) = 1`, along a modified spray, `σ(p)` is the time to the surface
`⟪x, v⟫ = 0` and `ψ` is a cut-off, `1` on the chord states. -/
theorem connW : ConnWStatement := by
  intro N G r₀ R c₀ C M A hsm hr₀ hrR hc₀ hC hM hg hconv hA
  have hR : 0 < R := hr₀.trans hrR
  have hG3 := hsm.smooth
  have hd : Differentiable ℝ G := hG3.differentiable (by norm_num)
  have hco : PointwiseCoercive G := fun x => by
    obtain ⟨c, hc, h⟩ := hsm.coercive x
    exact ⟨c, hc, fun w => by have := h w; rw [sq, ← mul_assoc]; exact this⟩
  have hκ := convexConst_pos hC hconv
  have hX2 := contDiff_geoField_wAccel (κ := convexConst c₀ C M R) (R := R)
    (V := chordSpeed c₀) hG3 hco
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_wAccel (κ := convexConst c₀ C M R) (R := R)
    (V := chordSpeed c₀) hG3 hco
  have hY := lipschitzWith_neg hX
  have hΦ : ContDiff ℝ 2 (fun z : (E3 × E3) × ℝ => twoFlow hX hY z.1 z.2) :=
    contDiff_twoFlow hX hY hX2
  -- the cut-off connection and its bound
  set A' : E3 × E3 → Mat N := fun p => cutBump R (chordSpeed c₀) p • A p.1 p.2 with hA'def
  have hAp : ContDiff ℝ 3 (fun p : E3 × E3 => A p.1 p.2) :=
    (hA.comp contDiff_fst).clm_apply contDiff_snd
  have hA'3 : ContDiff ℝ 3 A' := (cutBump R (chordSpeed c₀)).contDiff.smul hAp
  have hA'c : HasCompactSupport A' :=
    (cutBump R (chordSpeed c₀)).hasCompactSupport.smul_right
  obtain ⟨K₀, hK₀⟩ := hA'3.continuous.bounded_above_of_compact_support hA'c
  have hK0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0)
  set L := chordLen c₀ C M R
  set ρ : ℝ := ‖(1 : Mat N)‖ * rexp (K₀ * L) with hρdef
  have hρ : 0 ≤ ρ := by positivity
  -- the clip in the matrix coordinate
  let χb : ContDiffBump (0 : Mat N) :=
    { rIn := ρ + 1, rOut := ρ + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  set χ : Mat N → ℝ := ⇑χb with hχdef
  obtain ⟨Kc, hXc⟩ := exists_lipschitz_connField (χ := χ) hX (hA'3.of_le (by norm_num)) hA'c
    (χb.contDiff) χb.hasCompactSupport
  have hYc := lipschitzWith_neg hXc
  have hΦc : ContDiff ℝ 2 (fun z : ((E3 × E3) × Mat N) × ℝ => twoFlow hXc hYc z.1 z.2) :=
    contDiff_twoFlow hXc hYc (contDiff_connField hX2 (hA'3.of_le (by norm_num)) χb.contDiff)
  set U : E3 × E3 → ℝ → Mat N := fun p s => (twoFlow hXc hYc (p, 1) s).2 with hUdef
  have hU0 : ∀ p, U p 0 = 1 := fun p => by simp [hUdef, twoFlow_zero]
  have hUd : ∀ p s, HasDerivAt (U p) (-(χ (U p s) • A' (twoFlow hX hY p s)) * U p s) s :=
    fun p s => hasDerivAt_connU hX hY hXc hYc p 1 s
  have hχ0 : ∀ m, 0 ≤ χ m := fun m => χb.nonneg
  have hχ1 : ∀ m, χ m ≤ 1 := fun m => χb.le_one
  have hUunit : ∀ p s, IsUnit (U p s) := fun p s =>
    isUnit_connU hX hY hXc hYc hA'3.continuous hK₀ χb.continuous hχ0 hχ1 p s
  have hUn : ∀ p s, ‖U p s‖ ≤ ‖(1 : Mat N)‖ * rexp (K₀ * |s|) := fun p s =>
    norm_connU_le hX hY hXc hYc hK₀ hχ0 hχ1 p s
  have hχeq : ∀ p s, |s| ≤ L → χ (U p s) = 1 := fun p s hs => by
    refine χb.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖U p s‖ ≤ ρ := (hUn p s).trans (by
      rw [hρdef]
      gcongr)
    change ‖U p s‖ ≤ ρ + 1
    linarith
  -- the states where the cut-off is `1`
  have hDo := isOpen_crossDom hX hY hκ hG3 hco
  set Kset : Set (E3 × E3) := {p | 1 / C ≤ ‖p.2‖ ^ 2 ∧
    ∃ s ∈ Icc (-L) L, radMom (twoFlow hX hY p s) = 0} with hKdef
  have hKcl : IsClosed Kset := by
    have : CompactSpace (Icc (-L) L) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hS : IsClosed {z : (E3 × E3) × Icc (-L) L |
        radMom (twoFlow hX hY z.1 (z.2 : ℝ)) = 0} := by
      have hc : Continuous fun z : (E3 × E3) × Icc (-L) L => twoFlow hX hY z.1 (z.2 : ℝ) :=
        hΦ.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq ((continuous_fst.comp hc).inner (continuous_snd.comp hc))
        continuous_const
    have hP := isClosedMap_fst_of_compactSpace _ hS
    have e : Kset = {p : E3 × E3 | 1 / C ≤ ‖p.2‖ ^ 2} ∩ (Prod.fst '' {z : (E3 × E3) ×
        Icc (-L) L | radMom (twoFlow hX hY z.1 (z.2 : ℝ)) = 0}) := by
      ext p
      constructor
      · rintro ⟨h1, s, hs, h0⟩
        exact ⟨h1, ⟨(p, ⟨s, hs⟩), h0, rfl⟩⟩
      · rintro ⟨h1, ⟨z, h0, rfl⟩⟩
        exact ⟨h1, z.2, z.2.2, h0⟩
    rw [e]
    exact (isClosed_le continuous_const (continuous_snd.norm.pow 2)).inter hP
  have hKD : Kset ⊆ crossDom hX hY := fun p ⟨h1, s, _, h0⟩ => by
    refine ⟨fun h => ?_, s, h0⟩
    rw [h, norm_zero] at h1
    have : 0 < 1 / C := by positivity
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  obtain ⟨U', hU'o, hKU', hU'D⟩ := normal_exists_closure_subset hKcl hDo hKD
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, E3 × E3)) (n := 2)
    hU'o.isClosed_compl hKcl (disjoint_compl_left_iff_subset.2 hKU')
  have hψs : ContDiff ℝ 2 ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψout : ∀ q, q ∉ U' → ψ q = 0 := fun q hq => by
    simpa using hψ0 (show q ∈ U'ᶜ from hq)
  -- the transport time
  set τ : E3 × E3 → ℝ := fun q => ψ q * crossT hX hY q with hτdef
  have hτ : ContDiff ℝ 2 τ := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q ∈ closure U'
    · have hqD : q ∈ crossDom hX hY := hU'D hq
      exact hψs.contDiffAt.mul
        ((contDiffOn_crossT hX hY hκ hG3 hco q hqD).contDiffAt (hDo.mem_nhds hqD))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with q' hq'
      have h0 : ψ q' = 0 := hψout q' fun h => hq' (subset_closure h)
      simp [hτdef, h0]
  have hWc : ContDiff ℝ 2 (fun q : E3 × E3 => U q (τ q)) :=
    (contDiff_snd.comp hΦc).comp ((contDiff_id.prodMk contDiff_const).prodMk hτ)
  refine ⟨fun x v => U (x, v) (τ (x, v)), ⟨univ, isOpen_univ, subset_univ _, hWc.contDiffOn,
    fun x _ v _ => hUunit _ _⟩, ?_⟩
  intro γ γ' γ'' a b hab h ha hb t ht
  obtain ⟨⟨t₀, ht₀, hcross⟩, hlen⟩ := exists_chord_cross hc₀ hC hM hconv hg hab h ha hb
  have hflow : ∀ {t s : ℝ}, t ∈ Icc a b → t + s ∈ Icc a b →
      twoFlow hX hY (γ t, γ' t) s = (γ (t + s), γ' (t + s)) := fun ht hs =>
    twoFlow_chord hX hY hc₀ hC hM hconv hR hg hd hco h ht hs
  -- the transport time along the chord
  have hτt : ∀ t ∈ Icc a b, τ (γ t, γ' t) = t₀ - t := by
    intro t ht
    have hft : twoFlow hX hY (γ t, γ' t) (t₀ - t) = (γ t₀, γ' t₀) := by
      have := hflow (s := t₀ - t) ht (by rw [add_sub_cancel]; exact ht₀)
      rwa [add_sub_cancel] at this
    have hv : (γ t, γ' t).2 ≠ 0 := fun h0 => by
      have hu := h.unit t ht
      simp only at h0
      rw [h0] at hu
      simp at hu
    have hcT : crossT hX hY (γ t, γ' t) = t₀ - t :=
      crossT_eq hX hY hκ hv (by rw [hft]; exact hcross)
    have hKt : (γ t, γ' t) ∈ Kset := by
      refine ⟨one_div_le_normSq hC hg (h.in_shell t ht) (h.unit t ht), t₀ - t,
        ⟨by linarith [ht.2, ht₀.1], by linarith [ht.1, ht₀.2]⟩, by rw [hft]; exact hcross⟩
    have hψt : ψ (γ t, γ' t) = 1 := by simpa using hψ1 hKt
    rw [hτdef]
    simp only
    rw [hψt, hcT, one_mul]
  -- the transport along the chord
  have hAeq : ∀ u ∈ Icc a b, A' (γ u, γ' u) = A (γ u) (γ' u) := fun u hu => by
    rw [hA'def]
    simp only
    rw [cutBump_eq_one (h.in_shell u hu).2 (norm_le_chordSpeed hc₀ hg (h.in_shell u hu)
      (h.unit u hu)), one_smul]
  have hUc : ∀ {t s : ℝ}, t ∈ Icc a b → t + s ∈ Icc a b → |s| ≤ L →
      HasDerivAt (U (γ t, γ' t)) (-A (γ (t + s)) (γ' (t + s)) * U (γ t, γ' t) s) s := by
    intro t s ht hs hsL
    have h1 := hUd (γ t, γ' t) s
    rw [hχeq _ _ hsL, one_smul, hflow ht hs, hAeq _ hs] at h1
    exact h1
  set Vt : ℝ → Mat N := fun u => U (γ t₀, γ' t₀) (u - t₀) with hVtdef
  have hVd : ∀ u ∈ Icc a b, HasDerivAt Vt (-A (γ u) (γ' u) * Vt u) u := by
    intro u hu
    have hs : t₀ + (u - t₀) ∈ Icc a b := by rw [add_sub_cancel]; exact hu
    have hsL : |u - t₀| ≤ L := abs_le.2
      ⟨by linarith [hu.1, ht₀.2], by linarith [hu.2, ht₀.1]⟩
    have h1 := (hUc ht₀ hs hsL).comp_sub_const u t₀
    rw [add_sub_cancel] at h1
    exact h1
  -- the cocycle: `W(γ t) Vt(t) = 1`
  have hco1 : ∀ t ∈ Icc a b, U (γ t, γ' t) (t₀ - t) * Vt t = 1 := by
    intro t ht
    have hm : ∀ s ∈ uIcc 0 (t₀ - t), t + s ∈ Icc a b ∧ |s| ≤ L := by
      intro s hs
      rcases le_total 0 (t₀ - t) with h0 | h0
      · rw [uIcc_of_le h0] at hs
        exact ⟨⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht₀.2]⟩,
          abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, ht₀.2, ht.1]⟩⟩
      · rw [uIcc_of_ge h0] at hs
        exact ⟨⟨by linarith [hs.1, ht₀.1], by linarith [hs.2, ht.2]⟩,
          abs_le.2 ⟨by linarith [hs.1, ht₀.1, ht.2], by linarith [hs.2]⟩⟩
    have hfd : ∀ s ∈ uIcc 0 (t₀ - t), HasDerivAt
        (fun s => U (γ t, γ' t) s * Vt t - Vt (t + s))
        (-A (γ (t + s)) (γ' (t + s)) * (U (γ t, γ' t) s * Vt t - Vt (t + s))) s := by
      intro s hs
      obtain ⟨h1, h2⟩ := hm s hs
      have d1 := (hUc ht h1 h2).mul_const (Vt t)
      have d2 := HasDerivAt.comp_const_add t s (hVd (t + s) h1)
      convert d1.sub d2 using 1
      rw [mul_sub, mul_assoc]
    have hn := norm_le_of_linear (B := fun s => -A (γ (t + s)) (γ' (t + s))) (K := K₀)
      (fun s hs => by rw [norm_neg, ← hAeq _ (hm s hs).1]; exact hK₀ _) hfd
    simp only [hU0, one_mul, add_zero, sub_self, norm_zero, zero_mul] at hn
    have h0 := norm_le_zero_iff.1 hn
    rw [sub_eq_zero, add_sub_cancel] at h0
    rw [h0, hVtdef]
    simp only [sub_self, hU0]
  -- the conclusion at `t`
  refine ⟨hUunit _ _, ?_⟩
  have hinv : ∀ u ∈ Icc a b, U (γ u, γ' u) (τ (γ u, γ' u)) = Ring.inverse (Vt u) := by
    intro u hu
    rw [hτt u hu]
    exact (ring_inverse_eq (isUnit_of_mul_eq_one (hco1 u hu)) (hco1 u hu)).symm
  obtain ⟨w, hw⟩ := isUnit_of_mul_eq_one (hco1 t ht)
  have hfr := hasFDerivAt_ringInverse (𝕜 := ℝ) w
  rw [hw] at hfr
  have hfd := hfr.comp_hasDerivAt t (hVd t ht)
  refine (hfd.hasDerivWithinAt.congr_of_mem (fun u hu => hinv u hu) ht).congr_deriv ?_
  change _ = U (γ t, γ' t) (τ (γ t, γ' t)) ∘L A (γ t) (γ' t)
  rw [hinv t ht, ← hw, Ring.inverse_unit]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, neg_mul,
    mul_neg, neg_neg, mul_assoc, Units.mul_inv, mul_one]
  rfl

end MathlibExt.Analysis.Scattering.ThinCapConnW3D
