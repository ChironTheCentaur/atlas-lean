/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
public import MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D

/-!
# The 6×6 launch normalization of the weighted vector cap form (BR-12j, J2c)

The 3×3 normalization of `ConformalNormalizedWeightAmp3D` inverts the velocity block of the weight
at the launch, which need not be invertible. Here the chord transform is kept in phase space and
multiplied by the inverse of the full flow derivative `DΦ₂((z, ω), exit time)`, which is invertible
for every flow. The amplitude
`N(z, y, ω) = P_ω (D(z, ω)⁻¹ D(y, ω) (0, P_ω ·)).2`
is the identity on the diagonal, and the rest of the argument runs for any such amplitude.

* `AmpSmooth`, `ampForm`, `ampForm_error_le`: **the generic part.** For any amplitude map `N` that
  is `C²` near the launches and the identity on the diagonal, the thin-cap `A4` and `A1` bound the
  difference of the amplitude form and the flat one by `A h³ ∑ᵢ N_h(wᵢ)`, for every `A > 0`. Both
  sheets `±ω` are kept, and the exit radius enters only through `N`.
* `launchD`, `chord6`, `nVecCapForm6`, `nAmpMap6`: the 6×6 objects; `normalized6_integrand`: the
  form's integrand along a line is the amplitude integral.
* `LaunchSmooth6`: `DΦ` at the exit is `C²` and invertible near the cap. `launchSmooth6_flat`: it
  holds for the flat weight when `‖x₁‖ + ρ < R`; `chord_launchSmooth6` (#1631) proves it for the
  flow of every conformal pair of the package.
* `nVecCapForm6_flat`: for the flat weight the 6×6 form is #1612's `wVecCapForm`.
* `normalized6_error_le`: the result for a weight with `LaunchSmooth6`, and
  `chord_normalized6_error_le`: **the result for the flow of `e^{2f} g₁`**, for every pair with
  `f, g₁ ∈ C⁴` that the package accepts; `bump_normalized6_error_le`: for `g₁ = ⟨·,·⟩` and a
  bump `f` that is not zero on the shell. No invertibility hypothesis and no cone of directions:
  the chords are Euclidean lines, the Euclidean exit time is smooth for `|y| < R`, and `DΦ₂` is the
  derivative of a global flow, so trapping does not enter.

Scope. The chords are Euclidean lines, so `chord6` is #1579's chord transform when
`g₁ = ⟨·,·⟩`; for a curved `g₁` this is the Euclidean-background form of #1612. The exit sphere
`S_R` must lie strictly outside the cap (`‖x₁‖ + ρJ < R`). With #1600's exits on `S_R` itself this
leaves out the top levels `r_c ∈ (R - ρJ, R]`, so the bound feeds the line with a larger exit
sphere `R′ > R` (#1632's V6/V7), not #1600 at `R` directly.

Conditional: `A4Statement` is a hypothesis (owned by the thin-cap thread).

No mathematical novelty is claimed.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D

namespace MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## A generic amplitude -/

/-- An amplitude map `N(z, y, ω)` that is `C²` near the launches and the identity on `z = y`. -/
def AmpSmooth (N : T3 → E3 →L[ℝ] E3) (x₁ : E3) (ρ : ℝ) : Prop :=
  ∃ V : Set T3, IsOpen V ∧ launchK x₁ ρ ⊆ V ∧ ContDiffOn ℝ 2 N V ∧
    ∀ q ∈ V, q.1 = q.2.1 → N q = ContinuousLinearMap.id ℝ E3

open Classical in
/-- The amplitude on `launchK`, `0` off it. -/
noncomputable def ampCut (N : T3 → E3 →L[ℝ] E3) (x₁ : E3) (ρ : ℝ) : T3 → E3 →L[ℝ] E3 :=
  (launchK x₁ ρ).piecewise N 0

/-- One entry of the amplitude on the sheet of the direction `s • ω`. -/
noncomputable def ampEnt (N : T3 → E3 →L[ℝ] E3) (s : ℝ) (i j : Fin 3) (q : T3) : ℝ :=
  N (q.1, q.2.1, s • q.2.2) (EuclideanSpace.single j 1) i

/-- **The amplitude form**: the vector cap form whose chord integrand is `⟪w z, N w y⟫`. -/
noncomputable def ampForm (N : T3 → E3 →L[ℝ] E3) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ)
    (h : ℝ) (w : E3 → E3) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * ∫ ω : Dir, W h z ω *
    (∫ t : ℝ, ⟪w z, N (z, z + t • (ω : E3), ω) (w (z + t • (ω : E3)))⟫_ℝ)
      ∂(volume : Measure E3).toSphere

/-- The `(i, j)` entry of the cut amplitude minus the identity, between two values. -/
noncomputable def gEntN (N : T3 → E3 →L[ℝ] E3) (x₁ : E3) (ρJ : ℝ) (w : E3 → E3) (i j : Fin 3)
    (q : T3) : ℝ :=
  w q.1 i * (ampCut N x₁ ρJ q (EuclideanSpace.single j 1) i - if i = j then 1 else 0) * w q.2.1 j

/-- One sheet of the difference kernel, in the form `A4` reads it. -/
noncomputable def sheetDiffN (N : T3 → E3 →L[ℝ] E3) (χ : ℝ → ℝ) (x₁ : E3) (d ρ η h s : ℝ)
    (i j : Fin 3) (z y : E3) : ℝ :=
  h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h) *
    (sheetKer χ x₁ d h z (y - z) (dirAmp (ampEnt N s i j) (if i = j then 1 else 0) (z, y)) -
      sheetKer χ x₁ d h z (y - z) (if i = j then 1 else 0))

section Generic

variable {N : T3 → E3 →L[ℝ] E3} {x₁ : E3} {ρJ : ℝ} {w : E3 → E3} {m ρ : ℝ}

theorem AmpSmooth.continuousOn (hN : AmpSmooth N x₁ ρJ) : ContinuousOn N (launchK x₁ ρJ) := by
  obtain ⟨V, -, hKV, hC, -⟩ := hN
  exact hC.continuousOn.mono hKV

open Classical in
theorem measurable_ampCut (hN : AmpSmooth N x₁ ρJ) : Measurable (ampCut N x₁ ρJ) :=
  hN.continuousOn.measurable_piecewise continuousOn_const
    (isCompact_launchK x₁ ρJ).isClosed.measurableSet

open Classical in
theorem exists_norm_ampCut_le (hN : AmpSmooth N x₁ ρJ) :
    ∃ C, 0 ≤ C ∧ ∀ q, ‖ampCut N x₁ ρJ q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_launchK x₁ ρJ).exists_bound_of_continuousOn hN.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q => ?_⟩
  by_cases hq : q ∈ launchK x₁ ρJ
  · simp only [ampCut, piecewise_eq_of_mem _ _ _ hq]; exact (hC q hq).trans (le_max_left _ _)
  · simp only [ampCut, piecewise_eq_of_notMem _ _ _ hq, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

theorem ampCut_eq {z y ω : E3} (hz : z ∈ closedBall x₁ ρJ) (hy : y ∈ closedBall x₁ ρJ)
    (hω : ‖ω‖ = 1) : ampCut N x₁ ρJ (z, y, ω) = N (z, y, ω) := by
  classical
  have hm : ((z, y, ω) : T3) ∈ launchK x₁ ρJ := ⟨hz, hy, mem_sphere_zero_iff_norm.2 hω⟩
  simp only [ampCut, piecewise_eq_of_mem _ _ _ hm]

/-- **Every entry of the amplitude has `AmpBounds`**, on each sheet, with diagonal value `δ_ij`. -/
theorem ampEnt_ampBounds (hN : AmpSmooth N x₁ ρJ) {s : ℝ} (hs : |s| = 1) (i j : Fin 3) :
    ∃ C, 0 ≤ C ∧ AmpBounds x₁ ρJ C (if i = j then 1 else 0)
      (dirAmp (ampEnt N s i j) (if i = j then 1 else 0)) := by
  obtain ⟨V, hVo, hKV, hC, hdiag⟩ := hN
  have hcd : ContDiff ℝ 2 fun q : T3 => ((q.1, q.2.1, s • q.2.2) : T3) := by fun_prop
  have hc : Continuous fun q : T3 => ((q.1, q.2.1, s • q.2.2) : T3) := hcd.continuous
  refine ampBounds_of_diag (V := (fun q : T3 => ((q.1, q.2.1, s • q.2.2) : T3)) ⁻¹' V)
    (hVo.preimage hc) (fun q hq => ?_) (fun q hq => ?_) (fun z ω hq => ?_)
  · obtain ⟨h1, h2, h3⟩ := hq
    have h3' : ‖q.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 h3
    refine hKV ⟨h1, h2, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, hs, h3', one_mul]
  · have hA : ContDiffAt ℝ 2 (fun q : T3 => N (q.1, q.2.1, s • q.2.2)) q :=
      (hC.contDiffAt (hVo.mem_nhds hq)).comp q hcd.contDiffAt
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp q
      (hA.clm_apply contDiffAt_const)).contDiffWithinAt
  · have e := hdiag _ hq rfl
    simp only [ampEnt, e, ContinuousLinearMap.id_apply]
    simp [EuclideanSpace.single]

section
variable (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m) (hwr : ∀ z, ρ < ‖z‖ → w z = 0)
include hwm hwb hwr

theorem lineFn_ampCut (hN : AmpSmooth N x₁ ρJ) {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hCn : ∀ q, ‖ampCut N x₁ ρJ q‖ ≤ Cn) :
    LineFn (fun q : T3 => ⟪w q.1, ampCut N x₁ ρJ q (w q.2.1)⟫_ℝ) (m * (Cn * m)) ρ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hwb 0)
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · exact (hwm.comp measurable_fst).inner (measurable_clm_apply (measurable_ampCut hN)
      (hwm.comp (measurable_fst.comp measurable_snd)))
  · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hwb _) ?_ (norm_nonneg _) hm0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCn _) (hwb _) (norm_nonneg _)
      hCn0)
  · rcases hq with hq | hq <;> simp [hwr _ hq]

theorem lineFn_gEntN (hN : AmpSmooth N x₁ ρJ) {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hCn : ∀ q, ‖ampCut N x₁ ρJ q‖ ≤ Cn) (i j : Fin 3) :
    LineFn (gEntN N x₁ ρJ w i j) (m * (Cn + 1) * m) ρ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hwb 0)
  have hc : ∀ z k, |w z k| ≤ m := fun z k => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans (hwb z)
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · have h1 : Measurable fun q : T3 => ampCut N x₁ ρJ q (EuclideanSpace.single j 1) :=
      measurable_clm_apply (measurable_ampCut hN) measurable_const
    have h2 : Measurable fun q : T3 => ampCut N x₁ ρJ q (EuclideanSpace.single j 1) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h1
    have h3 : ∀ k, Measurable fun z : E3 => w z k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hwm
    exact (((h3 i).comp measurable_fst).mul (h2.sub_const _)).mul
      ((h3 j).comp (measurable_fst.comp measurable_snd))
  · have hM' : |ampCut N x₁ ρJ q (EuclideanSpace.single j 1) i -
        (if i = j then 1 else 0)| ≤ Cn + 1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [← Real.norm_eq_abs]
        refine (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        simpa using hCn q
      · split_ifs <;> simp
    rw [gEntN, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hc _ _) hM' (abs_nonneg _) hm0) (hc _ _) (abs_nonneg _)
      (by positivity)
  · rcases hq with hq | hq <;> simp [gEntN, hwr _ hq]

end

/-- **The difference of the amplitude forms, entry by entry.** -/
theorem ampForm_sub_eq (hN : AmpSmooth N x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (hρ : 0 ≤ ρ)
    {W : ℝ → E3 → Dir → ℝ} {B : ℝ} (h : ℝ) (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2)
    (hWb : ∀ z ω, |W h z ω| ≤ B) (hB : 0 ≤ B) (d r η : ℝ) :
    ampForm (ampCut N x₁ ρJ) x₁ d r η W h w -
        ampForm (fun _ => ContinuousLinearMap.id ℝ E3) x₁ d r η W h w =
      ∑ i, ∑ j, ∫ z, Real.exp (2 * capDepth x₁ d r η z / h) * ∫ ω : Dir, W h z ω *
        (∫ t : ℝ, gEntN N x₁ ρJ w i j (z, z + t • (ω : E3), ω))
          ∂(volume : Measure E3).toSphere := by
  obtain ⟨Cn, hCn0, hCn⟩ := exists_norm_ampCut_le hN
  obtain ⟨CE, hCE⟩ := exists_bound_capExp x₁ d r η h ρ
  have hE : Measurable fun z : E3 => Real.exp (2 * capDepth x₁ d r η z / h) := by
    unfold capDepth; fun_prop
  have f1 := lineFn_ampCut hwm hwb hwr hN hCn0 hCn
  have f2 := lineFn_flat (ρ := ρ) hwm hwb hwr
  have fe := lineFn_gEntN hwm hwb hwr hN hCn0 hCn
  simp only [ampForm, ContinuousLinearMap.id_apply]
  rw [← integral_sub (f1.integrable_z hρ hB hWm hWb hE hCE) (f2.integrable_z hρ hB hWm hWb hE hCE),
    ← integral_sum_sum fun i j => (fe i j).integrable_z hρ hB hWm hWb hE hCE]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_sub, ← integral_sub (f1.integrable_ω hρ hWm hWb z) (f2.integrable_ω hρ hWm hWb z)]
  simp only [← Finset.mul_sum]
  rw [← integral_sum_sum fun i j => (fe i j).integrable_ω hρ hWm hWb z]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← mul_sub, ← integral_sub (f1.integrable_t z ω (norm_dir ω))
      (f2.integrable_t z ω (norm_dir ω))]
  simp only [← Finset.mul_sum]
  rw [← integral_sum_sum fun i j => (fe i j).integrable_t z ω (norm_dir ω)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact inner_map_sub_inner _ _ _

/-- **One entry along all launches is a two-sheet kernel in the second point.** -/
theorem entry_dir_eqN (hN : AmpSmooth N x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hwr : ∀ z, ρ < ‖z‖ → w z = 0) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1) (d h : ℝ) (i j : Fin 3) (z : E3) :
    ∫ ω : Dir, capWeight χ x₁ d h z ω *
      (∫ t : ℝ, gEntN N x₁ ρJ w i j (z, z + t • (ω : E3), ω)) ∂(volume : Measure E3).toSphere =
    ∫ y, (gaussCut χ (ThinCapDefs3D.slope x₁ d h z (y - z)) *
        gEntN N x₁ ρJ w i j (z, y, nrm (y - z)) +
      gaussCut χ (-ThinCapDefs3D.slope x₁ d h z (y - z)) *
        gEntN N x₁ ρJ w i j (z, y, -nrm (y - z))) / ‖y - z‖ ^ 2 := by
  obtain ⟨Cn, hCn0, hCn⟩ := exists_norm_ampCut_le hN
  have fe := lineFn_gEntN hwm hwb hwr hN hCn0 hCn i j
  set W' : E3 → ℝ := fun u => gaussCut χ (inner ℝ (z + d • x₁) u / √h)
  set G : E3 → E3 → ℝ := fun ω v => gEntN N x₁ ρJ w i j (z, z + v, ω)
  have hW' : Measurable W' := by
    have : Continuous W' := by simp only [W', gaussCut]; fun_prop
    exact this.measurable
  have hG : Measurable fun p : E3 × E3 => G p.1 p.2 :=
    fe.1.comp (measurable_const.prodMk ((measurable_const.add measurable_snd).prodMk
      measurable_fst))
  have hT : ∀ ω v, ‖z‖ + ρ < ‖v‖ → G ω v = 0 := fun ω v hv => by
    refine fe.2.2 _ (Or.inr ?_)
    have := norm_sub_norm_le v (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm v] at this
    change ρ < ‖z + v‖
    linarith
  have e := integral_dir_eq_kernel_gen (W := W') (G := G) hW' (fun _ => abs_gaussCut_le hχ1 _) hG
    (fun ω v => fe.2.1 _) hT
  have e1 : ∀ ω : Dir, capWeight χ x₁ d h z ω = W' ω := fun ω => rfl
  simp only [e1]
  refine e.trans ?_
  rw [← integral_sub_right_eq_self _ z]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [W', G, add_sub_cancel, ← slope_eq, inner_neg_right, neg_div]

/-- **The entry kernel at two points of the cap is the two sheets of `A4`.** -/
theorem entry_point_eqN {χ : ℝ → ℝ} (hχe : ∀ l, χ (-l) = χ l) {d η h : ℝ} (hh : h ≠ 0)
    (i j : Fin 3) {z y : E3} (hz : z ∈ closedBall x₁ ρJ) (hy : y ∈ closedBall x₁ ρJ)
    (hzy : z ≠ y) :
    Real.exp (2 * capDepth x₁ d ρ η z / h) *
      ((gaussCut χ (ThinCapDefs3D.slope x₁ d h z (y - z)) *
          gEntN N x₁ ρJ w i j (z, y, nrm (y - z)) +
        gaussCut χ (-ThinCapDefs3D.slope x₁ d h z (y - z)) *
          gEntN N x₁ ρJ w i j (z, y, -nrm (y - z))) / ‖y - z‖ ^ 2) =
    h⁻¹ * (Real.exp (capDepth x₁ d ρ η z / h) * w z i) *
      ((Real.exp (capDepth x₁ d ρ η y / h) * w y j) *
        (sheetDiffN N χ x₁ d ρ η h 1 i j z y + sheetDiffN N χ x₁ d ρ η h (-1) i j z y)) := by
  have hV : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  have h1 : ‖nrm (y - z)‖ = 1 := norm_nrm hV
  have h2 : ‖-nrm (y - z)‖ = 1 := by rw [norm_neg, h1]
  have hE : Real.exp (2 * capDepth x₁ d ρ η z / h) = h⁻¹ * Real.exp (capDepth x₁ d ρ η z / h) *
      Real.exp (capDepth x₁ d ρ η y / h) *
        (h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) := by
    have : h⁻¹ * h = 1 := inv_mul_cancel₀ hh
    rw [show h⁻¹ * Real.exp (capDepth x₁ d ρ η z / h) * Real.exp (capDepth x₁ d ρ η y / h) *
        (h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) =
        (h⁻¹ * h) * (Real.exp (capDepth x₁ d ρ η z / h + capDepth x₁ d ρ η y / h +
          (capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) by
      rw [Real.exp_add, Real.exp_add]; ring, this, one_mul]
    congr 1; ring
  rw [hE]
  simp only [sheetDiffN, sheetKer, gEntN, dirAmp, hzy, ite_false, ampEnt, one_smul, neg_one_smul,
    ampCut_eq hz hy h1, ampCut_eq hz hy h2, gaussCut_neg hχe]
  rw [div_eq_mul_inv]
  ring

/-- **One entry of the difference as a two-point kernel form.** -/
theorem entry_form_eqN (hN : AmpSmooth N x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) {d η h : ℝ} (hw0 : ∀ z ∉ lensCap x₁ d ρ η, w z = 0)
    (hcap : lensCap x₁ d ρ η ⊆ closedBall x₁ ρJ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1) (hχe : ∀ l, χ (-l) = χ l) (hh : h ≠ 0) {O : E3 ≃ₗᵢ[ℝ] E3}
    (i j : Fin 3) {k : E3 × E3 → ℝ}
    (hk : ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η, z ≠ y →
      sheetDiffN N χ x₁ d ρ η h 1 i j z y + sheetDiffN N χ x₁ d ρ η h (-1) i j z y =
        k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)), chart h ((1 + d) * ρ - η) (O (y + d • x₁))))
    : ∫ z, Real.exp (2 * capDepth x₁ d ρ η z / h) * ∫ ω : Dir, capWeight χ x₁ d h z ω *
        (∫ t : ℝ, gEntN N x₁ ρJ w i j (z, z + t • (ω : E3), ω))
          ∂(volume : Measure E3).toSphere =
      h⁻¹ * ∫ z, Real.exp (capDepth x₁ d ρ η z / h) * w z i * ∫ y,
        Real.exp (capDepth x₁ d ρ η y / h) * w y j *
          k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
            chart h ((1 + d) * ρ - η) (O (y + d • x₁))) := by
  have hwr : ∀ z, ρ < ‖z‖ → w z = 0 := fun z hz => hw0 z fun hc => absurd hc.1 (not_le.2 hz)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [entry_dir_eqN hN hwm hwb hwr hχ hχ1 d h i j z]
  by_cases hz : z ∈ lensCap x₁ d ρ η
  swap
  · simp [gEntN, hw0 z hz]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ z := by
    have h0 : ({z}ᶜ : Set E3) ∈ ae (volume : Measure E3) :=
      compl_mem_ae_iff.2 (measure_singleton z)
    exact Filter.mem_of_superset h0 fun y hy => by simpa using hy
  refine integral_congr_ae (hne.mono fun y hyz => ?_)
  beta_reduce
  by_cases hy : y ∈ lensCap x₁ d ρ η
  · rw [entry_point_eqN hχe hh i j (hcap hz) (hcap hy) (Ne.symm hyz), hk z hz y hy (Ne.symm hyz)]
    ring
  · simp [gEntN, hw0 y hy]

end Generic

/-- **The amplitude error on thin caps, for any amplitude with `AmpSmooth`.** Under the thin-cap
`A4`, for every `A > 0` there is a cap radius below which, for all small `h`, the difference of the
amplitude form and the flat one is at most `A h³ ∑ᵢ N_h(wᵢ)`. -/
theorem ampForm_error_le (hA4 : A4Statement) {lam : ℝ} (hlam : 0 < lam)
    {N : T3 → E3 →L[ℝ] E3} {x₁ : E3} {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3}
    {χ : ℝ → ℝ} (hN : AmpSmooth N x₁ ρJ) (hρJ : 0 < ρJ) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hO : O x₁ = ρ • EuclideanSpace.single 2 1)
    (hχ : SlopeCut χ S) :
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (ampForm (ampCut N x₁ ρJ) x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
              ampForm (fun _ => ContinuousLinearMap.id ℝ E3) x₁ d ρ η
                (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) := by
  obtain ⟨c, hc, H⟩ := hA4
  obtain ⟨C, hC, hA1⟩ := a1 lam c hlam hc
  have hp := fun i j => ampEnt_ampBounds hN (s := 1) (by norm_num) i j
  have hn := fun i j => ampEnt_ampBounds hN (s := -1) (by norm_num) i j
  choose Cp hCp0 hCp using hp
  choose Cn hCn0 hCn using hn
  set CJ := ∑ i, ∑ j, (Cp i j + Cn i j)
  have hCJ0 : 0 ≤ CJ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (hCp0 i j) (hCn0 i j)
  have hCpJ : ∀ i j, Cp i j ≤ CJ := fun i j =>
    (le_add_of_nonneg_right (hCn0 i j)).trans
      (le_sum_sum (fun i j => add_nonneg (hCp0 i j) (hCn0 i j)) i j)
  have hCnJ : ∀ i j, Cn i j ≤ CJ := fun i j =>
    (le_add_of_nonneg_left (hCp0 i j)).trans
      (le_sum_sum (fun i j => add_nonneg (hCp0 i j) (hCn0 i j)) i j)
  intro A hA
  set A' := A / (12 * C)
  have hA' : 0 < A' := by positivity
  have hψ := smallInvExp_sub x₁
  obtain ⟨ρ₁', hρ₁', H1⟩ := H ρ d S 1 ρJ CJ x₁ O χ _ hρ hx hd0 hd1 hO hχ hψ hρJ hCJ0 A' hA'
  obtain ⟨ρ₀', hρ₀', H0⟩ := H ρ d S 0 ρJ CJ x₁ O χ _ hρ hx hd0 hd1 hO hχ hψ hρJ hCJ0 A' hA'
  refine ⟨min (min ρ₁' ρ₀') ρJ, by positivity, fun η hη hcap => ?_⟩
  have c1 : lensCap x₁ d ρ η ⊆ ball x₁ ρ₁' :=
    hcap.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have c0 : lensCap x₁ d ρ η ⊆ ball x₁ ρ₀' :=
    hcap.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
  have cJ : lensCap x₁ d ρ η ⊆ closedBall x₁ ρJ :=
    hcap.trans ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)
  obtain ⟨h₁, hh₁, K1⟩ := H1 η hη c1
  obtain ⟨h₂, hh₂, K0⟩ := H0 η hη c0
  refine ⟨min h₁ h₂, by positivity, fun h hh ρ₁ hρ₁ hlens w m hwm hwb hw0 => ?_⟩
  have hh0 : 0 < h := hh.1
  have hI1 : h ∈ Ioo 0 h₁ := ⟨hh0, hh.2.trans_le (min_le_left _ _)⟩
  have hI0 : h ∈ Ioo 0 h₂ := ⟨hh0, hh.2.trans_le (min_le_right _ _)⟩
  -- the kernels of the two sheets, entry by entry
  have kern : ∀ (s : ℝ) (Cs : Fin 3 → Fin 3 → ℝ), (∀ i j, Cs i j ≤ CJ) →
      (∀ i j, AmpBounds x₁ ρJ (Cs i j) (if i = j then 1 else 0)
        (dirAmp (ampEnt N s i j) (if i = j then 1 else 0))) → ∀ i j,
      ∃ k : E3 × E3 → ℝ, RateKernel c k A' ∧ ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η,
        z ≠ y → sheetDiffN N χ x₁ d ρ η h s i j z y =
          k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
            chart h ((1 + d) * ρ - η) (O (y + d • x₁))) := by
    intro s Cs hCs hJ i j
    have hab := AmpBounds.mono (hJ i j) (hCs i j)
    by_cases hij : i = j
    · simp only [hij, ite_true] at hab
      obtain ⟨k, hk, he⟩ := K1 h hI1 _ hab
      exact ⟨k, hk, fun z hz y hy hzy => by rw [← he z hz y hy hzy]; simp [sheetDiffN, hij]⟩
    · simp only [hij, ite_false] at hab
      obtain ⟨k, hk, he⟩ := K0 h hI0 _ hab
      exact ⟨k, hk, fun z hz y hy hzy => by rw [← he z hz y hy hzy]; simp [sheetDiffN, hij]⟩
  choose kp hkp hkpe using kern 1 Cp hCpJ hCp
  choose kn hkn hkne using kern (-1) Cn hCnJ hCn
  -- the difference, entry by entry
  have hwr : ∀ z, ρ < ‖z‖ → w z = 0 := fun z hz => hw0 z fun hc => absurd hc.1 (not_le.2 hz)
  have hχc : Continuous χ := hχ.smooth.continuous
  rw [ampForm_sub_eq hN hwm hwb hwr hρ.le h (measurable_capWeight hχc x₁ d h)
    (fun _ _ => abs_gaussCut_le hχ.mem _) zero_le_one d ρ η]
  set Nh : Fin 3 → ℝ := fun i => capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i)
  have hE : ∀ i j, |∫ z, Real.exp (2 * capDepth x₁ d ρ η z / h) * ∫ ω : Dir,
      capWeight χ x₁ d h z ω * (∫ t : ℝ, gEntN N x₁ ρJ w i j (z, z + t • (ω : E3), ω))
        ∂(volume : Measure E3).toSphere| ≤ h ^ 3 * (C * (A' + A') * (Nh i + Nh j)) := by
    intro i j
    rw [entry_form_eqN (k := fun p => kp i j p + kn i j p) hN hwm hwb hw0 cJ hχc hχ.mem hχ.even
      hh0.ne' i j fun z hz y hy hzy => by rw [hkpe i j z hz y hy hzy, hkne i j z hz y hy hzy]]
    have hb := abs_kernel_cap_le hA1 (RateKernel.add (hkp i j) (hkn i j)) (capFn_comp hwm hwb hw0 i)
      (capFn_comp hwm hwb hw0 j) hh0 hρ₁ hx hd0.le hlens
    rw [abs_mul, abs_of_pos (inv_pos.2 hh0)]
    calc h⁻¹ * _ ≤ h⁻¹ * (h ^ 4 * (C * (A' + A') * (Nh i + Nh j))) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hh0.le)
      _ = _ := by field_simp
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (h ^ 3)⁻¹ * |∑ i, ∑ j, _| ≤
        (h ^ 3)⁻¹ * ∑ i, ∑ j, h ^ 3 * (C * (A' + A') * (Nh i + Nh j)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hE i j))) (by positivity)
    _ = A * ∑ i, Nh i := by
        simp only [Fin.sum_univ_three, A']
        field_simp
        ring

/-! ## The 6×6 normalization -/

/-- The full flow derivative from the launch `(y, ω)` to the exit through `S_R`. -/
noncomputable def launchD (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (y ω : E3) : E6 →L[ℝ] E6 :=
  DΦ (y, ω) (exitTime R y ω)

/-- The phase-space chord transform of `P_ω w` along the line `t ↦ z + t ω`: #1612's `wChord`
without taking the velocity component. -/
noncomputable def chord6 (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (w : E3 → E3) (z ω : E3) : E6 :=
  ∫ t : ℝ, DΦ (z + t • ω, ω) (exitTime R z ω - t) (0, householderR ω (w (z + t • ω)))

/-- **The 6×6 launch-normalized vector cap form**: the phase-space chord transform at the launch
`(z, ω)` multiplied by `DΦ₂((z, ω), exit time)⁻¹`, then its velocity component paired with
`P_ω w(z)`. The launch weight is a bounded linear map of the chord data, which #1600's `L`
allows. -/
noncomputable def nVecCapForm6 (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) *
    ∫ ω : Dir, W h z ω * ⟪householderR ω (w z),
      (Ring.inverse (launchD DΦ R z ω) (chord6 DΦ R w z ω)).2⟫_ℝ ∂(volume : Measure E3).toSphere

/-- **The 6×6 normalized amplitude**: `P_ω (D(z, ω)⁻¹ D(y, ω) (0, P_ω ·)).2`. -/
noncomputable def nAmpMap6 (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (q : T3) : E3 →L[ℝ] E3 :=
  (refl q.2.2).comp ((ContinuousLinearMap.snd ℝ E3 E3).comp
    ((Ring.inverse (launchD DΦ R q.1 q.2.2)).comp ((launchD DΦ R q.2.1 q.2.2).comp
      ((ContinuousLinearMap.inr ℝ E3 E3).comp (refl q.2.2)))))

/-- **The launch smoothness.** Near `closedBall x₁ ρ × S²`, the flow derivative at the exit is
`C²` in the launch and invertible. #1631's `chord_launchSmooth6` proves it for the flow of every
conformal pair of the package with `f, g₁ ∈ C⁴` and `‖x₁‖ + ρ < R`. -/
def LaunchSmooth6 (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρ : ℝ) : Prop :=
  ∃ U : Set (E3 × E3), IsOpen U ∧ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1 ⊆ U ∧
    ContDiffOn ℝ 2 (fun p : E3 × E3 => launchD DΦ R p.1 p.2) U ∧
    ∀ p ∈ U, IsUnit (launchD DΦ R p.1 p.2)

theorem nAmpMap6_diag {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {z ω : E3} (hω : ω ≠ 0)
    (hu : IsUnit (launchD DΦ R z ω)) :
    nAmpMap6 DΦ R (z, z, ω) = ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h := congrArg (fun T : E6 →L[ℝ] E6 => T (0, refl ω u)) (Ring.inverse_mul_cancel _ hu)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h
  have h2 := congrArg (fun T : E3 →L[ℝ] E3 => T u) (refl_refl hω)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  simp only [nAmpMap6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h,
    ContinuousLinearMap.coe_snd', h2, ContinuousLinearMap.id_apply]

theorem contDiffAt_nAmpMap6 {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {U : Set (E3 × E3)}
    (hUo : IsOpen U) (hC : ContDiffOn ℝ 2 (fun p : E3 × E3 => launchD DΦ R p.1 p.2) U)
    (hunit : ∀ p ∈ U, IsUnit (launchD DΦ R p.1 p.2)) {q : T3}
    (h1 : (q.1, q.2.2) ∈ U) (h2 : (q.2.1, q.2.2) ∈ U) (h3 : q.2.2 ≠ 0) :
    ContDiffAt ℝ 2 (nAmpMap6 DΦ R) q := by
  have c1 : ContDiffAt ℝ 2 (fun q : T3 => ((q.1, q.2.2) : E3 × E3)) q := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun q : T3 => ((q.2.1, q.2.2) : E3 × E3)) q := by fun_prop
  have hB1 : ContDiffAt ℝ 2 (fun q : T3 => launchD DΦ R q.1 q.2.2) q :=
    (hC.contDiffAt (hUo.mem_nhds h1)).comp (g := fun p : E3 × E3 => launchD DΦ R p.1 p.2) q c1
  have hB2 : ContDiffAt ℝ 2 (fun q : T3 => launchD DΦ R q.2.1 q.2.2) q :=
    (hC.contDiffAt (hUo.mem_nhds h2)).comp (g := fun p : E3 × E3 => launchD DΦ R p.1 p.2) q c2
  have hI : ContDiffAt ℝ 2 (fun q : T3 => Ring.inverse (launchD DΦ R q.1 q.2.2)) q := by
    have hu := hunit _ h1
    have : CompleteSpace (E6 →L[ℝ] E6) := FiniteDimensional.completeSpace ℝ _
    have := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit
    rw [hu.unit_spec] at this
    exact this.comp q hB1
  have cω : ContDiffAt ℝ 2 (fun q : T3 => q.2.2) q := by fun_prop
  have hP : ContDiffAt ℝ 2 (fun q : T3 => refl q.2.2) q :=
    (contDiffAt_refl h3).comp (g := refl) q cω
  have hS : ContDiffAt ℝ 2 (fun _ : T3 => ContinuousLinearMap.snd ℝ E3 E3) q := contDiffAt_const
  have hL : ContDiffAt ℝ 2 (fun _ : T3 => ContinuousLinearMap.inr ℝ E3 E3) q := contDiffAt_const
  exact hP.clm_comp (hS.clm_comp (hI.clm_comp (hB2.clm_comp (hL.clm_comp hP))))

/-- `LaunchSmooth6` gives the amplitude hypothesis of the generic part. -/
theorem LaunchSmooth6.ampSmooth {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchSmooth6 DΦ R x₁ ρ) : AmpSmooth (nAmpMap6 DΦ R) x₁ ρ := by
  obtain ⟨U, hUo, hKU, hC, hunit⟩ := hM
  refine ⟨{q : T3 | (q.1, q.2.2) ∈ U ∧ (q.2.1, q.2.2) ∈ U ∧ q.2.2 ≠ 0}, ?_, ?_, ?_, ?_⟩
  · have c1 : Continuous fun q : T3 => ((q.1, q.2.2) : E3 × E3) := by fun_prop
    have c2 : Continuous fun q : T3 => ((q.2.1, q.2.2) : E3 × E3) := by fun_prop
    have c3 : Continuous fun q : T3 => q.2.2 := by fun_prop
    exact (hUo.preimage c1).inter ((hUo.preimage c2).inter (isOpen_ne_fun c3 continuous_const))
  · intro q hq
    obtain ⟨h1, h2, h3⟩ : q.1 ∈ closedBall x₁ ρ ∧ q.2.1 ∈ closedBall x₁ ρ ∧ q.2.2 ∈ sphere 0 1 :=
      hq
    have h3' : ‖q.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 h3
    exact ⟨hKU ⟨h1, h3⟩, hKU ⟨h2, h3⟩, fun h => by simp [h] at h3'⟩
  · intro q hq
    exact (contDiffAt_nAmpMap6 hUo hC hunit hq.1 hq.2.1 hq.2.2).contDiffWithinAt
  · rintro ⟨z, y, ω⟩ hq (rfl : z = y)
    exact nAmpMap6_diag hq.2.2 (hunit _ hq.1)

/-! ## The form along one line -/

theorem chord6_eq (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (w : E3 → E3) {z ω : E3}
    (hω : ‖ω‖ = 1) : chord6 DΦ R w z ω =
      ∫ t : ℝ, launchD DΦ R (z + t • ω) ω (0, householderR ω (w (z + t • ω))) := by
  simp only [chord6, launchD, exitTime_add hω]

/-- **The 6×6 normalized integrand along one line**, as an integral of the amplitude. -/
theorem normalized6_integrand {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {w : E3 → E3} {z ω : E3}
    (hω : ‖ω‖ = 1) (hi : Integrable fun t : ℝ =>
      launchD DΦ R (z + t • ω) ω (0, householderR ω (w (z + t • ω)))) :
    ⟪householderR ω (w z), (Ring.inverse (launchD DΦ R z ω) (chord6 DΦ R w z ω)).2⟫_ℝ =
      ∫ t : ℝ, ⟪w z, nAmpMap6 DΦ R (z, z + t • ω, ω) (w (z + t • ω))⟫_ℝ := by
  rw [chord6_eq DΦ R w hω, ← refl_eq_householder hω, refl_symm]
  set L : E6 →L[ℝ] E3 := (refl ω).comp ((ContinuousLinearMap.snd ℝ E3 E3).comp
    (Ring.inverse (launchD DΦ R z ω)))
  have hL : ∀ X : E6, refl ω (Ring.inverse (launchD DΦ R z ω) X).2 = L X := fun X => rfl
  rw [hL, ← L.integral_comp_comm hi, ← integral_inner (L.integrable_comp hi)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [L, nAmpMap6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd', refl_eq_householder hω]

/-- A bounded measurable function supported in a ball is integrable along every line. -/
theorem integrable_line_gen {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : E3 → E} {m ρ : ℝ} (hFm : Measurable F)
    (hm : ∀ z, ‖F z‖ ≤ m) (hF : ∀ z, ρ < ‖z‖ → F z = 0) (z ω : E3) (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => F (z + t • ω) := by
  set A := ‖z‖ + ρ
  refine Integrable.mono' (g := (Icc (-A) A).indicator fun _ => m)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    (hFm.comp (measurable_const.add (measurable_id.smul_const ω))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-A) A
  · rw [indicator_of_mem ht]; exact hm _
  · rw [indicator_of_notMem ht, hF _ ?_, norm_zero]
    have h1 : A < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    have h2 := norm_sub_norm_le (t • ω) (-z)
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm] at h2
    linarith

open Classical in
/-- The flow derivative at the exit on `closedBall x₁ ρ × S²`, `0` off it. -/
noncomputable def launchCut (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρ : ℝ) :
    E3 × E3 → E6 →L[ℝ] E6 :=
  (closedBall x₁ ρ ×ˢ sphere (0 : E3) 1).piecewise (fun p => launchD DΦ R p.1 p.2) 0

section Line

variable {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρJ : ℝ} {w : E3 → E3} {m ρ : ℝ}

theorem continuousOn_launchD (hM : LaunchSmooth6 DΦ R x₁ ρJ) :
    ContinuousOn (fun p : E3 × E3 => launchD DΦ R p.1 p.2) (closedBall x₁ ρJ ×ˢ sphere 0 1) := by
  obtain ⟨U, hUo, hKU, hC, -⟩ := hM
  exact hC.continuousOn.mono hKU

open Classical in
theorem measurable_launchCut (hM : LaunchSmooth6 DΦ R x₁ ρJ) :
    Measurable (launchCut DΦ R x₁ ρJ) :=
  (continuousOn_launchD hM).measurable_piecewise continuousOn_const
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).isClosed.measurableSet

open Classical in
theorem exists_norm_launchCut_le (hM : LaunchSmooth6 DΦ R x₁ ρJ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ‖launchCut DΦ R x₁ ρJ p‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₁ ρJ).prod (isCompact_sphere (0 : E3) 1)
    ).exists_bound_of_continuousOn (continuousOn_launchD hM)
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hq : p ∈ closedBall x₁ ρJ ×ˢ sphere (0 : E3) 1
  · simp only [launchCut, piecewise_eq_of_mem _ _ _ hq]; exact (hC p hq).trans (le_max_left _ _)
  · simp only [launchCut, piecewise_eq_of_notMem _ _ _ hq, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

/-- Along a line, the phase-space integrand is integrable. -/
theorem integrable_launchLine (hM : LaunchSmooth6 DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (z : E3) {ω : E3} (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => launchD DΦ R (z + t • ω) ω (0, householderR ω (w (z + t • ω))) := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_launchCut_le hM
  set F : E3 → E6 := fun y => launchCut DΦ R x₁ ρJ (y, ω) (0, householderR ω (w y))
  have hF : ∀ y, launchD DΦ R y ω (0, householderR ω (w y)) = F y := fun y => by
    by_cases hy : w y = 0
    · simp [F, hy, householderR, Prod.mk_zero_zero]
    · have hm : (y, ω) ∈ closedBall x₁ ρJ ×ˢ sphere (0 : E3) 1 :=
        ⟨hws y hy, mem_sphere_zero_iff_norm.2 hω⟩
      classical
      simp only [F, launchCut, piecewise_eq_of_mem _ _ _ hm]
  simp only [hF]
  refine integrable_line_gen (m := Cv * m) (ρ := ρ) ?_ (fun y => ?_) (fun y hy => ?_) z ω hω
  · have h1 : Measurable fun y : E3 => launchCut DΦ R x₁ ρJ (y, ω) :=
      (measurable_launchCut hM).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun y : E3 => ((0 : E3), householderR ω (w y)) := by
      simp only [← householderCLM_apply]
      exact measurable_const.prodMk ((householderCLM ω).continuous.measurable.comp hwm)
    have hc : Continuous fun p : (E6 →L[ℝ] E6) × E6 => p.1 p.2 := continuous_fst.clm_apply
      continuous_snd
    exact hc.measurable2 h1 h2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hn : ‖((0 : E3), householderR ω (w y))‖ = ‖w y‖ := by
      rw [Prod.norm_def, norm_zero, norm_householderR_unit hω]
      exact max_eq_right (norm_nonneg _)
    rw [hn]
    exact mul_le_mul (hCv _) (hwb y) (norm_nonneg _) hCv0
  · simp [F, hwr y hy, householderR, Prod.mk_zero_zero]

open Classical in
/-- **The 6×6 integrand along a line, with the cut amplitude.** -/
theorem normalized6_integrand_cut (hM : LaunchSmooth6 DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (z : E3) {ω : E3} (hω : ‖ω‖ = 1) :
    ⟪householderR ω (w z), (Ring.inverse (launchD DΦ R z ω) (chord6 DΦ R w z ω)).2⟫_ℝ =
      ∫ t : ℝ, ⟪w z, ampCut (nAmpMap6 DΦ R) x₁ ρJ (z, z + t • ω, ω) (w (z + t • ω))⟫_ℝ := by
  by_cases hz : w z = 0
  · simp [hz, householderR]
  rw [normalized6_integrand hω (integrable_launchLine hM hwm hwb hws hwr z hω)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases hy : w (z + t • ω) = 0
  · simp [hy]
  · beta_reduce
    rw [ampCut_eq (hws z hz) (hws _ hy) hω]

/-- **The 6×6 form is the amplitude form** of the cut amplitude. -/
theorem nVecCapForm6_eq (hM : LaunchSmooth6 DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) :
    nVecCapForm6 DΦ R x₀ d r η W h w = ampForm (ampCut (nAmpMap6 DΦ R) x₁ ρJ) x₀ d r η W h w := by
  have k : ∀ z (ω : Dir), ⟪householderR ω (w z), (Ring.inverse (launchD DΦ R z ω)
      (chord6 DΦ R w z ω)).2⟫_ℝ = ∫ t : ℝ, ⟪w z, ampCut (nAmpMap6 DΦ R) x₁ ρJ
        (z, z + t • (ω : E3), ω) (w (z + t • (ω : E3)))⟫_ℝ := fun z ω =>
    normalized6_integrand_cut hM hwm hwb hws hwr z (norm_dir ω)
  simp only [nVecCapForm6, ampForm, k]

end Line

/-! ## The flat weight -/

/-- The flat flow derivative `flatD τ` is invertible, with inverse `flatD (-τ)`. -/
noncomputable def flatDUnit (τ : ℝ) : (E6 →L[ℝ] E6)ˣ where
  val := flatD τ
  inv := flatD (-τ)
  val_inv := ContinuousLinearMap.ext fun p => by
    simp only [mul_apply_eq_comp, flatD_apply, one_apply_eq_self]
    ext <;> simp
  inv_val := ContinuousLinearMap.ext fun p => by
    simp only [mul_apply_eq_comp, flatD_apply, one_apply_eq_self]
    ext <;> simp

theorem nAmpMap6_flat (R : ℝ) {q : T3} (hω : q.2.2 ≠ 0) :
    nAmpMap6 flatWeight R q = ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun u => ?_
  have hinv : Ring.inverse (flatD (exitTime R q.1 q.2.2)) =
      flatD (-exitTime R q.1 q.2.2) := Ring.inverse_unit (flatDUnit _)
  have h2 := congrArg (fun T : E3 →L[ℝ] E3 => T u) (refl_refl hω)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  simp only [nAmpMap6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coe_snd', launchD, flatWeight, hinv, flatD_apply]
  exact h2

/-- **The flat weight has `LaunchSmooth6`** when the cap stays strictly inside the exit sphere. -/
theorem launchSmooth6_flat {R : ℝ} {x₁ : E3} {ρ : ℝ} (hR : ‖x₁‖ + ρ < R) :
    LaunchSmooth6 flatWeight R x₁ ρ := by
  refine ⟨ball (0 : E3) R ×ˢ univ, isOpen_ball.prod isOpen_univ, ?_, ?_, ?_⟩
  · rintro ⟨y, ω⟩ ⟨hy, -⟩
    refine ⟨?_, mem_univ _⟩
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x₁) + x₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x₁‖ + ‖x₁‖ := norm_add_le _ _
      _ < R := by linarith
  · intro p hp
    have hp1 : ‖p.1‖ < R := mem_ball_zero_iff.1 hp.1
    have he : ContDiffAt ℝ 2 (fun q : E3 × E3 => exitTime R q.1 q.2) p :=
      (contDiffAt_exitTime hp1).of_le le_top
    have hf : (fun q : E3 × E3 => launchD flatWeight R q.1 q.2) =
        fun q => ContinuousLinearMap.id ℝ E6 + exitTime R q.1 q.2 • flatGen := rfl
    rw [hf]
    exact (contDiffAt_const.add (he.smul contDiffAt_const)).contDiffWithinAt
  · intro p _
    exact ⟨flatDUnit _, rfl⟩

/-- **For the flat weight the 6×6 form is the flat amplitude form.** -/
theorem nVecCapForm6_flat_eq {R : ℝ} {x₁ : E3} {ρJ m ρ : ℝ} {w : E3 → E3}
    (hR : ‖x₁‖ + ρJ < R) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) :
    nVecCapForm6 flatWeight R x₀ d r η W h w =
      ampForm (fun _ => ContinuousLinearMap.id ℝ E3) x₀ d r η W h w := by
  have k : ∀ z (ω : Dir), ⟪householderR ω (w z), (Ring.inverse (launchD flatWeight R z ω)
      (chord6 flatWeight R w z ω)).2⟫_ℝ = ∫ t : ℝ, ⟪w z, ContinuousLinearMap.id ℝ E3
        (w (z + t • (ω : E3)))⟫_ℝ := fun z ω => by
    have hω := norm_dir ω
    have hω0 : (ω : E3) ≠ 0 := fun h => by simp [h] at hω
    rw [normalized6_integrand hω (integrable_launchLine (launchSmooth6_flat hR) hwm hwb hws hwr z
      hω)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [nAmpMap6_flat R (q := (z, z + t • (ω : E3), (ω : E3))) hω0]
  simp only [nVecCapForm6, ampForm, k]

/-- **For the flat weight the 6×6 form is #1612's form** (and so, by `wVecCapForm_flat`, #1592's
`vecCapForm`). -/
theorem nVecCapForm6_flat {R : ℝ} {x₁ : E3} {ρJ m ρ : ℝ} {w : E3 → E3}
    (hR : ‖x₁‖ + ρJ < R) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) :
    nVecCapForm6 flatWeight R x₀ d r η W h w = wVecCapForm flatWeight R x₀ d r η W h w := by
  rw [nVecCapForm6_flat_eq hR hwm hwb hws hwr, ← nVecCapForm_flat]
  have k : ∀ z (ω : Dir), ⟪householderR ω (w z), Ring.inverse (velBlock flatWeight R z ω)
      (wChord flatWeight R w z ω)⟫_ℝ = ∫ t : ℝ, ⟪w z, ContinuousLinearMap.id ℝ E3
        (w (z + t • (ω : E3)))⟫_ℝ := fun z ω =>
    flat_integrand_line hwm hwb hwr z (norm_dir ω)
  simp only [nVecCapForm, ampForm, k]

/-! ## The result -/

/-- **J2c, 6×6: the launch-normalized conformal weight error is small against the half norm.**
Under the thin-cap `A4` and `LaunchSmooth6` with the exit sphere strictly outside the cap
(`‖x₁‖ + ρJ < R`), for every `A > 0` there is a cap radius below which, for all small `h`, the
difference of the 6×6 normalized vector cap forms is at most `A h³ ∑ᵢ N_h(wᵢ)`. -/
theorem normalized6_error_le (hA4 : A4Statement) {lam : ℝ} (hlam : 0 < lam)
    {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3}
    {χ : ℝ → ℝ} (hM : LaunchSmooth6 DΦ R x₁ ρJ) (hR : ‖x₁‖ + ρJ < R) (hρJ : 0 < ρJ)
    (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hχ : SlopeCut χ S) :
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm6 DΦ R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
              nVecCapForm6 flatWeight R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) := by
  intro A hA
  obtain ⟨ρ₀, hρ₀, H⟩ := ampForm_error_le hA4 hlam hM.ampSmooth hρJ hρ hx hd0 hd1 hO hχ A hA
  refine ⟨min ρ₀ ρJ, by positivity, fun η hη hcap => ?_⟩
  obtain ⟨h₀, hh₀, K⟩ := H η hη (hcap.trans (ball_subset_ball (min_le_left _ _)))
  refine ⟨h₀, hh₀, fun h hh ρ₁ hρ₁ hlens w m hwm hwb hw0 => ?_⟩
  have cJ : lensCap x₁ d ρ η ⊆ closedBall x₁ ρJ :=
    hcap.trans ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)
  have hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ := fun z hz => by
    by_contra hc; exact hz (hw0 z fun hl => hc (cJ hl))
  have hwr : ∀ z, ρ < ‖z‖ → w z = 0 := fun z hz => hw0 z fun hc => absurd hc.1 (not_le.2 hz)
  rw [nVecCapForm6_eq hM hwm hwb hws hwr, nVecCapForm6_flat_eq hR hwm hwb hws hwr]
  exact K h hh ρ₁ hρ₁ hlens w m hwm hwb hw0

/-! ## The flow of a conformal pair -/

section Package

open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
  (conformalChordFlowOfMetric ConformalC2Extension)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
  (conformalChange conformalChange_apply conformalChange_eq_of_eq_zero)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (euclid_collarMetricBounds)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D (chord_launchSmooth6)

set_option maxSynthPendingDepth 3

/-- **J2c, 6×6, for the flow of `e^{2f} g₁`.** For every conformal pair that the flow package
accepts, with `f, g₁ ∈ C⁴`, the conclusion of `normalized6_error_le` holds for the package's flow
derivative `DΦ₂`, with the exit sphere `S_Rx` strictly outside the cap. Only `A4` is assumed. The
chords are Euclidean lines: this is #1579's transform for `g₁ = ⟨·,·⟩` (see the module docstring
for the exit sphere). -/
theorem chord_normalized6_error_le (hA4 : A4Statement) {lam : ℝ} (hlam : 0 < lam)
    {f : E3 → ℝ} {g₁ : Form3D} {c₀ : ℝ} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R C M c₀' C' M' : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hg₄ : ContDiff ℝ 4 g₁) (hf₄ : ContDiff ℝ 4 f)
    {Rx : ℝ} {x₁ : E3} {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {χ : ℝ → ℝ} (hRx : ‖x₁‖ + ρJ < Rx)
    (hρJ : 0 < ρJ) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hχ : SlopeCut χ S) :
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm6 (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ Rx
              x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
            nVecCapForm6 flatWeight Rx x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) :=
  normalized6_error_le hA4 hlam (chord_launchSmooth6 hR hc₀ hc₀' hg₁ hg₂ hE hg₄ hf₄ hRx) hRx hρJ
    hρ hx hd0 hd1 hO hχ

/-! ### A conformal factor that is not zero on the shell -/

/-- The centre of the bump, on the sphere of radius `3/4` inside the shell `1/2 ≤ ‖z‖ ≤ 1`. -/
noncomputable def bumpC : E3 := (3 / 4 : ℝ) • EuclideanSpace.single 2 1

theorem norm_bumpC : ‖bumpC‖ = 3 / 4 := by
  rw [bumpC, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

theorem bumpC_mem_shell : bumpC ∈ outerShell3D (1 / 2) 1 := by
  refine ⟨?_, ?_⟩ <;> rw [norm_bumpC] <;> norm_num

/-- A smooth bump in the shell: `1` on the ball of radius `1/16` about `bumpC`, `0` outside the
ball of radius `1/8`, with values in `[0, 1]`. -/
noncomputable def bumpF : E3 → ℝ :=
  ((⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩ : ContDiffBump bumpC) : E3 → ℝ)

theorem bumpF_center : bumpF bumpC = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simp)

/-- The conformal factor is not zero, at a point of the shell. -/
theorem bumpF_ne_zero_on_shell : ∃ x ∈ outerShell3D (1 / 2) 1, bumpF x ≠ 0 :=
  ⟨bumpC, bumpC_mem_shell, by rw [bumpF_center]; exact one_ne_zero⟩

theorem bumpF_ne_zero : bumpF ≠ 0 := fun h => by
  have := congrFun h bumpC
  rw [bumpF_center] at this
  exact one_ne_zero this

theorem bumpF_nonneg (x : E3) : 0 ≤ bumpF x := ContDiffBump.nonneg _

theorem bumpF_le_one (x : E3) : bumpF x ≤ 1 := ContDiffBump.le_one _

theorem contDiff_bumpF {n : ℕ∞} : ContDiff ℝ n bumpF :=
  ContDiffBump.contDiff _

theorem exists_norm_fderiv_bumpF_le : ∃ B, ∀ x, ‖fderiv ℝ bumpF x‖ ≤ B := by
  have hc : HasCompactSupport bumpF := ContDiffBump.hasCompactSupport _
  exact ((contDiff_bumpF (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))

/-- A bound for the derivative of the bump. -/
noncomputable def bumpB : ℝ := exists_norm_fderiv_bumpF_le.choose

theorem norm_fderiv_bumpF_le (x : E3) : ‖fderiv ℝ bumpF x‖ ≤ bumpB :=
  exists_norm_fderiv_bumpF_le.choose_spec x

/-- The derivative of the metric `e^{2 bumpF} ⟨·,·⟩`. -/
noncomputable def bumpDg (x a b : E3) : E3 →L[ℝ] ℝ :=
  (2 * Real.exp (2 * bumpF x) * ⟪a, b⟫_ℝ) • fderiv ℝ bumpF x

theorem conformal_bump_apply (z a b : E3) :
    conformalChange bumpF euclid3D z a b = Real.exp (2 * bumpF z) * ⟪a, b⟫_ℝ := by
  rw [conformalChange_apply, euclid3D, innerSL_apply_apply]

/-- The bounds of the package for `g₂ = e^{2 bumpF} ⟨·,·⟩` on the shell `1/2 ≤ ‖z‖ ≤ 1`: since
`0 ≤ bumpF ≤ 1`, the metric lies between `⟨·,·⟩` and `e² ⟨·,·⟩`. -/
theorem bump_collarMetricBounds :
    CollarMetricBounds (conformalChange bumpF euclid3D) bumpDg (1 / 2) 1 1 (Real.exp 2)
      (2 * Real.exp 2 * bumpB) := by
  refine ⟨fun x _ u w => ?_, ?_, fun x _ a b => ?_, fun x _ w => ?_, fun x _ w => ?_,
    fun x _ u v w => ?_⟩
  · rw [conformal_bump_apply, conformal_bump_apply, real_inner_comm]
  · have : Continuous (conformalChange bumpF euclid3D) := by
      unfold conformalChange euclid3D
      exact ((continuous_const.mul (contDiff_bumpF (n := 0)).continuous).rexp).smul
        continuous_const
    exact this.continuousOn
  · have hf : HasFDerivAt bumpF (fderiv ℝ bumpF x) x :=
      ((contDiff_bumpF (n := 1)).differentiable one_ne_zero x).hasFDerivAt
    have h := (((hf.const_mul 2).exp).mul_const ⟪a, b⟫_ℝ).hasFDerivWithinAt
      (s := Metric.closedBall (0 : E3) 1)
    have e : (fun y => conformalChange bumpF euclid3D y a b) =
        fun y => Real.exp (2 * bumpF y) * ⟪a, b⟫_ℝ := funext fun y => conformal_bump_apply y a b
    rw [e]
    convert h using 1
    ext v
    simp only [bumpDg, smul_apply, smul_eq_mul]
    ring
  · rw [conformal_bump_apply, real_inner_self_eq_norm_sq, one_mul]
    have : 1 ≤ Real.exp (2 * bumpF x) := Real.one_le_exp (by linarith [bumpF_nonneg x])
    nlinarith [sq_nonneg ‖w‖]
  · rw [conformal_bump_apply, real_inner_self_eq_norm_sq]
    have : Real.exp (2 * bumpF x) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by linarith [bumpF_le_one x])
    nlinarith [sq_nonneg ‖w‖]
  · have hE : Real.exp (2 * bumpF x) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by linarith [bumpF_le_one x])
    have hB := norm_fderiv_bumpF_le x
    have hfw : |fderiv ℝ bumpF x w| ≤ bumpB * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have huv : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    have hB0 : 0 ≤ bumpB := (norm_nonneg _).trans hB
    simp only [bumpDg, smul_apply, smul_eq_mul, abs_mul, abs_two,
      abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (2 * bumpF x) * |⟪u, v⟫_ℝ| * |fderiv ℝ bumpF x w|
        ≤ 2 * Real.exp 2 * (‖u‖ * ‖v‖) * (bumpB * ‖w‖) := by
          gcongr
      _ = 2 * Real.exp 2 * bumpB * ‖u‖ * ‖v‖ * ‖w‖ := by ring

theorem bump_extension : ConformalC2Extension bumpF euclid3D 1 where
  metric := contDiff_const
  lower := fun x w => by
    rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  factor := contDiff_bumpF

/-- **An instance with a conformal factor that is not zero on the shell.** For `g₁ = ⟨·,·⟩`,
`f = bumpF` (a bump centred at a point of the shell `1/2 ≤ ‖z‖ ≤ 1`, `bumpF_ne_zero_on_shell`),
the package's flow satisfies the 6×6 bound, for every cap with the exit sphere outside it. -/
theorem bump_normalized6_error_le (hA4 : A4Statement) {lam : ℝ} (hlam : 0 < lam)
    {Rx : ℝ} {x₁ : E3} {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {χ : ℝ → ℝ} (hRx : ‖x₁‖ + ρJ < Rx)
    (hρJ : 0 < ρJ) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hO : O x₁ = ρ • EuclideanSpace.single 2 1) (hχ : SlopeCut χ S) :
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm6 (conformalChordFlowOfMetric one_pos one_pos one_pos
              euclid_collarMetricBounds bump_collarMetricBounds bump_extension).DΦ₂ Rx
              x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
            nVecCapForm6 flatWeight Rx x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) :=
  chord_normalized6_error_le hA4 hlam one_pos one_pos one_pos euclid_collarMetricBounds
    bump_collarMetricBounds bump_extension contDiff_const contDiff_bumpF hRx hρJ hρ hx hd0 hd1 hO
    hχ

end Package

end MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
