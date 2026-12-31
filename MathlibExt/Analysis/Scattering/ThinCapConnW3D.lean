/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttW3D

/-!
# The connection weight of the shell (BR-13n, `connW`)

PARTIAL: statement and linear-ODE tools only.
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

end MathlibExt.Analysis.Scattering.ThinCapConnW3D
