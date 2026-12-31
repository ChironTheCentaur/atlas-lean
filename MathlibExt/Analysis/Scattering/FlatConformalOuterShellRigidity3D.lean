/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
public import MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D
public import MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D
public import MathlibExt.Analysis.Scattering.VecThinCapGlue3D
public import MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D
public import MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D

/-!
# Flat conformal outer-shell rigidity (BR-12j, WIRE-A4)

For `g₁ = ⟨·,·⟩` and `g₂ = e^{2f} ⟨·,·⟩` with `f ∈ C⁴` vanishing outside the ball of radius
`R`, the same lens data on the outer sphere `S_R` forces `f = 0` on the shell `r₀ ≤ ‖x‖ ≤ R`. This
is the Euclidean case of the curved line V0–V7; the file supplies the one estimate that line leaves
open for it, #1600's cap estimate `VecLensCapCoercivity` for the package's conformal flow, and
wires it through #1641's `v6` and `v7`.

## Main results

* `flat_conformal_rigidity_of_A4` (headline): the theorem, with the thin-cap `A4Statement` as its
  only analytic hypothesis besides the data. `flat_conformal_rigidity`: the same with
  `ThinCapDifferenceKernel3D.a4` plugged in, unconditional.
* `bump_not_sameShellLensData`: the instance with `f ≠ 0`. For #1636's bump (not zero on the shell
  `1/2 ≤ ‖z‖ ≤ 1`) the theorem applies and says the lens data differ from the flat ones.
* `vecChordTransform_euclid_eq_chord6`: for **any** weight `DΦ`, through a point of the open ball in
  a unit direction whose line clears the core, every chord of #1600's `IsVecChordTransform` is the
  segment of the line between its exits, and its transform is #1636's `chord6 DΦ R F z ω`
  (`exitTime_eq_of_exits`: the forward exit parameter is `exitTime`). The choice made in
  `vecChordTransform` does not matter.
* `vecCapForm_eq_nVecCapForm6`: with the launch weight `nLaunch` (`capWeight ψ` times `P_ω` of the
  velocity part of `DΦ((z, ω), exit)⁻¹`, cut off off the cap's ball), #1600's `vecCapForm` is
  #1636's `nVecCapForm6`, exactly. `exists_norm_launchInv_le`: the weight is bounded.
* `vecLensCapCoercivity_conformal`: #1600's estimate for the flow of `e^{2f} ⟨·,·⟩` built at `R'`,
  at every point of every level `r_c < R'`, for every small depth, on the shell `‖x‖ ≥ r_c - 2η`.
  #1629's flat primal bound `κ ∑ N_h ≤ h⁻³ (flat form)` and #1636's error bound with `A = κ/2` give
  `(κ/2) ∑ N_h ≤ h⁻³ (conformal form)`; #1629's duality turns that into the estimate, with
  `c = κ / (6K)` and `k = 1`.
* `perCapVanishing_conformal`: #1600's one-cap argument (`V6a`) for that flow.
* `collarMetricBounds_conformal_euclid`, `conformalC2Extension_euclid`: the package bounds of `g₂`
  on every shell (`e^{-2B₀} ≤ e^{2f} ≤ e^{2B₀}`, `Dg₂ = confDg f`) and the extension hypotheses,
  from `f` alone. So `CollarMetricBounds` for `g₂` at `R'` is not a hypothesis.

## Scope

* `g₁` is Euclidean, so chords are straight lines and `chord6` is #1579's transform. The exit
  sphere of the estimate is `S_{R+1}`: #1636 needs it strictly outside the caps, and #1641's
  `v7` uses the data lemma (#1638) to move the data from `S_R` to it.
* The data hypothesis is #1579's `SameShellLensData` on `S_R` with `Dg₂ = confDg f`, the derivative
  of `e^{2f} ⟨·,·⟩`.
* Caps have `d = 1`; the constant `lam` of the half norm is `1`.

## References

No mathematical novelty is claimed. The theorem is the Euclidean, three-dimensional case of
Stefanov–Uhlmann–Vasy's global lens rigidity in a conformal class under a strictly convex foliation
(2016, Theorem 1.2), here with the foliation by spheres and only the chords that stay in the shell.
Uniqueness of a conformal factor from boundary data goes back to Mukhometov and to Croke (for
simple metrics, with all chords); the radial case to Herglotz and Wiechert–Zoeppritz.

* R. G. Mukhometov, *On a problem of reconstructing Riemannian metrics*, Siberian Math. J. 22
  (1981), 420–433.
* C. B. Croke, *Rigidity and the distance between boundary points*, J. Differential Geom. 33
  (1991), 445–464.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Topology Real
open scoped ContDiff InnerProductSpace
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D (E6 flatWeight)
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D (householderR)
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
  (refl refl_eq_householder refl_symm norm_householderR_unit)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
  (conformalChordFlowOfMetric ConformalC2Extension)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
  (conformalChange conformalChange_apply)
open MathlibExt.Analysis.Scattering.ChordLaunchSmooth6_3D (chord_launchSmooth6)
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
  (bumpF bumpC norm_bumpC contDiff_bumpF bumpF_ne_zero_on_shell)
open MathlibExt.Analysis.Scattering.ThinCapDefs3D (A4Statement SlopeCut)
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D (CapFn)
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D (capHalfNorm)
open MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D
  (exists_capForm_lower_unif exists_vec_cap_duality vec_dual_of_primal)
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D

/-! ## Every Euclidean chord transform is the line transform -/

section Chord

variable {r₀ R : ℝ} {z w : E3} {F : E3 → E3}

theorem reflL_eq_householderR (v u : E3) : reflL v u = householderR v u := by
  rw [reflL_apply, householderR, real_inner_self_eq_norm_sq]

/-- The forward exit parameter of a line through `z` with both exits at `a < b` is `exitTime`. -/
theorem exitTime_eq_of_exits (hw : ‖w‖ = 1) {a b : ℝ} (hab : a < b) (ha : ‖z + a • w‖ = R)
    (hb : ‖z + b • w‖ = R) : exitTime R z w = b := by
  have ea := norm_add_smul_sq z hw a
  have eb := norm_add_smul_sq z hw b
  rw [ha] at ea; rw [hb] at eb
  have hs : a + b + 2 * inner ℝ z w = 0 := by
    have : (a - b) * (a + b + 2 * inner ℝ z w) = 0 := by linear_combination eb - ea
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  have hpos : 0 ≤ b + inner ℝ z w := by linarith
  have hsq : inner ℝ z w ^ 2 + R ^ 2 - ‖z‖ ^ 2 = (b + inner ℝ z w) ^ 2 := by
    linear_combination eb
  rw [exitTime, hsq, Real.sqrt_sq hpos]
  ring

/-- **The Euclidean chord transform is the 6×6 line transform**, for any weight `DΦ`: through a
point `z` of the open ball, in a unit direction whose line clears the core, every chord of #1600's
`IsVecChordTransform` is the segment of the line between its exits, and its transform is
`chord6 DΦ R F z w` of #1636. -/
theorem vecChordTransform_euclid_eq_chord6 (DΦ : Weight) (hR : 0 < R) (hz : ‖z‖ < R)
    (hw : ‖w‖ = 1) (hcl : ∀ t : ℝ, r₀ ≤ ‖z + t • w‖) (hFR : ∀ x : E3, R < ‖x‖ → F x = 0) :
    vecChordTransform euclid3D (fun _ _ _ => 0) DΦ r₀ R F z w = chord6 DΦ R F z w := by
  have hall : ∀ I, IsVecChordTransform euclid3D (fun _ _ _ => 0) DΦ r₀ R F z w I →
      I = chord6 DΦ R F z w := by
    rintro I ⟨γ, γ', γ'', T, t₀, hγ, ht₀, hz0, hv0, hm1, hp1, rfl⟩
    have hT := hγ.hτ
    have aff := euclid_geodesic_affine hγ
    have hv : γ' (-T) = w := by rw [← hv0, (aff t₀ ht₀).1]
    have hline : ∀ t ∈ Icc (-T) T, γ t = z + (t - t₀) • w ∧ γ' t = w := fun t ht => by
      refine ⟨?_, (aff t ht).1.trans hv⟩
      rw [(aff t ht).2, hv, ← hz0, (aff t₀ ht₀).2, hv]
      module
    set b := T - t₀ with hb
    set G : ℝ → E3 × E3 := fun u =>
      DΦ (z + u • w, w) (b - u) (0, householderR w (F (z + u • w))) with hG
    have hcongr : EqOn (fun s => DΦ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, projP euclid3D (γ (s - T)) (γ' (s - T)) (F (γ (s - T)))))
        (fun s => G (s - (T + t₀))) (uIcc 0 (2 * T)) := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hs' : s - T ∈ Icc (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨e1, e2⟩ := hline _ hs'
      have e3 : s - T - t₀ = s - (T + t₀) := by ring
      have e4 : 2 * T - s = b - (s - (T + t₀)) := by rw [hb]; ring
      simp only [e1, e2, e3, e4, projP_euclid, reflL_eq_householderR, G]
    have ha : ‖z + (-T - t₀) • w‖ = R := by
      rw [← (hline (-T) ⟨le_rfl, by linarith⟩).1]; exact hm1
    have hb' : ‖z + b • w‖ = R := by
      rw [hb, ← (hline T ⟨by linarith, le_rfl⟩).1]; exact hp1
    have hexit : exitTime R z w = b := exitTime_eq_of_exits hw (by linarith) ha hb'
    rw [chordTransform, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_right G, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, chord6, hexit]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hu' : u ∉ Icc (-T - t₀) b := by
      rw [hb, show -T - t₀ = 0 - (T + t₀) by ring, show T - t₀ = 2 * T - (T + t₀) by ring]
      exact hu
    have h0 := hFR _ (lt_norm_of_notMem hw (by linarith) ha hb' hu')
    simp only [G, h0, householderR, inner_zero_left, mul_zero, zero_smul, sub_zero, smul_zero]
    exact map_zero _
  -- one chord exists: the segment of the line between its exits
  set s := inner ℝ z w
  have hq0 : 0 ≤ s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set q := √(s ^ 2 + R ^ 2 - ‖z‖ ^ 2)
  have hq2 : q ^ 2 = s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hq0
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : |s| < q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg z])
  have hsl := neg_abs_le s
  have hsr := le_abs_self s
  have key : ∀ t : ℝ, ‖z + (t - s) • w‖ ^ 2 = R ^ 2 + (t ^ 2 - q ^ 2) := fun t => by
    rw [norm_add_smul_sq _ hw, hq2]; ring
  have hgeo : IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) (fun t => z + (t - s) • w)
      (fun _ => w) (fun _ => 0) r₀ R q :=
    { hτ := by linarith [abs_nonneg s]
      in_shell := fun t ht => by
        refine ⟨hcl _, ?_⟩
        have h1 : t ^ 2 ≤ q ^ 2 := by nlinarith [ht.1, ht.2]
        have := key t
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (by nlinarith)
      hasDeriv_γ := fun t _ => by
        simpa using (((hasDerivAt_id t).sub_const s).smul_const w).const_add z |>.hasDerivWithinAt
      hasDeriv_γ' := fun t _ => hasDerivWithinAt_const _ _ _
      ode := fun t _ v => by simp [euclid3D, koszulForm]
      unit := fun t _ => by
        change inner ℝ w w = 1
        rw [real_inner_self_eq_norm_sq, hw, one_pow] }
  have hnorm : ∀ t : ℝ, t ^ 2 = q ^ 2 → ‖z + (t - s) • w‖ = R := fun t ht => by
    have := key t; rw [ht, sub_self, add_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  have hex : ∃ I, IsVecChordTransform euclid3D (fun _ _ _ => 0) DΦ r₀ R F z w I :=
    ⟨_, _, _, _, q, s, hgeo, ⟨by linarith, by linarith⟩, by simp, rfl,
      hnorm _ (by ring), hnorm _ rfl, rfl⟩
  rw [vecChordTransform, dite_eq_left hex]
  exact hall _ hex.choose_spec

end Chord

/-! ## The launch weight and the form -/

section Form

variable {DΦ : Weight} {R : ℝ} {x₁ : E3} {ρ : ℝ}

/-- The inverse of the flow derivative at the exit, on `closedBall x₁ ρ × S²`, and `0` off it. -/
def launchInv (DΦ : Weight) (R : ℝ) (x₁ : E3) (ρ : ℝ) (p : E3 × E3) : E6 →L[ℝ] E6 :=
  Ring.inverse (launchCut DΦ R x₁ ρ p)

open Classical in
theorem launchInv_of_mem {p : E3 × E3} (hp : p ∈ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1) :
    launchInv DΦ R x₁ ρ p = Ring.inverse (launchD DΦ R p.1 p.2) := by
  simp only [launchInv, launchCut, piecewise_eq_of_mem _ _ _ hp]

open Classical in
/-- **The inverse is bounded**: on the compact set the derivative is continuous and invertible,
so its inverse is continuous there; off it the inverse is `0`. -/
theorem exists_norm_launchInv_le (hM : LaunchSmooth6 DΦ R x₁ ρ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ‖launchInv DΦ R x₁ ρ p‖ ≤ C := by
  have hcD := continuousOn_launchD hM
  obtain ⟨U, -, hKU, -, hunit⟩ := hM
  set K := closedBall x₁ ρ ×ˢ sphere (0 : E3) 1
  have hc : ContinuousOn (fun p : E3 × E3 => Ring.inverse (launchD DΦ R p.1 p.2)) K := by
    intro p hp
    have hu := hunit p (hKU hp)
    have : CompleteSpace (E6 →L[ℝ] E6) := FiniteDimensional.completeSpace ℝ _
    have h1 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h1
    exact h1.comp_continuousWithinAt (f := fun p : E3 × E3 => launchD DΦ R p.1 p.2) (hcD p hp)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₁ ρ).prod (isCompact_sphere (0 : E3) 1)
    ).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hq : p ∈ K
  · rw [launchInv_of_mem hq]; exact (hC p hq).trans (le_max_left _ _)
  · have h0 : launchCut DΦ R x₁ ρ p = 0 := piecewise_eq_of_notMem _ _ _ hq
    rw [launchInv, h0, Ring.inverse_zero, norm_zero]
    exact le_max_right _ _

/-- **The launch weight**: `capWeight ψ` times `P_ω` of the velocity part of
`DΦ((z, ω), exit time)⁻¹`, cut off outside `closedBall x₁ ρ × S²`. With it #1600's `vecCapForm` is
#1636's `nVecCapForm6`. -/
def nLaunch (DΦ : Weight) (R : ℝ) (x₁ : E3) (ρ : ℝ) (ψ : ℝ → ℝ) (d h : ℝ) (z : E3) (θ : Dir) :
    (E3 × E3) →L[ℝ] E3 :=
  capWeight ψ x₁ d h z θ •
    (householderCLM θ).comp ((ContinuousLinearMap.snd ℝ E3 E3).comp (launchInv DΦ R x₁ ρ (z, θ)))

theorem norm_householderCLM_le (θ : Dir) : ‖householderCLM (θ : E3)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [householderCLM_apply, norm_householderR_unit (norm_dir θ), one_mul]

theorem norm_nLaunch_le {ψ : ℝ → ℝ} (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) {C : ℝ}
    (hC : ∀ p, ‖launchInv DΦ R x₁ ρ p‖ ≤ C) (d h : ℝ) (z : E3) (θ : Dir) :
    ‖nLaunch DΦ R x₁ ρ ψ d h z θ‖ ≤ C := by
  rw [nLaunch, norm_smul, Real.norm_eq_abs]
  have h1 := abs_gaussCut_le (fun l => (hψ l).1) (fun l => (hψ l).2)
    (inner ℝ (z + d • x₁) (θ : E3) / √h)
  have h2 : ‖(householderCLM (θ : E3)).comp ((ContinuousLinearMap.snd ℝ E3 E3).comp
      (launchInv DΦ R x₁ ρ (z, θ)))‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc ‖householderCLM (θ : E3)‖ * ‖(ContinuousLinearMap.snd ℝ E3 E3).comp
            (launchInv DΦ R x₁ ρ (z, θ))‖ ≤ 1 * (1 * C) := by
            refine mul_le_mul (norm_householderCLM_le θ) ((ContinuousLinearMap.opNorm_comp_le _
              _).trans (mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (hC _) (norm_nonneg _)
              zero_le_one)) (norm_nonneg _) zero_le_one
        _ = C := by ring)
  calc |capWeight ψ x₁ d h z θ| * _ ≤ 1 * C := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = C := one_mul C

theorem householderR_symm {θ : E3} (hθ : ‖θ‖ = 1) (a b : E3) :
    ⟪a, householderR θ b⟫_ℝ = ⟪householderR θ a, b⟫_ℝ := by
  rw [← refl_eq_householder hθ, ← refl_eq_householder hθ, refl_symm]

/-- **#1600's form with the launch weight `nLaunch` is #1636's 6×6 form**, for the Euclidean
metric and any weight `DΦ`, on a cap strictly inside the exit sphere and inside the cut-off ball. -/
theorem vecCapForm_eq_nVecCapForm6 {r₀ r d η S h : ℝ} {ψ : ℝ → ℝ} {F : E3 → E3} (hR : 0 < R)
    (hrR : r < R) (hx : ‖x₁‖ = r) (hd : 0 ≤ d) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) (hh : 0 < h)
    (hS : ∀ l, S ≤ |l| → ψ l = 0) (hcap : lensCap x₁ d r η ⊆ closedBall x₁ ρ)
    (hF : ∀ z ∉ lensCap x₁ d r η, F z = 0) :
    vecCapForm euclid3D (fun _ _ _ => 0) DΦ r₀ R x₁ d r η (nLaunch DΦ R x₁ ρ ψ d) h F =
      nVecCapForm6 DΦ R x₁ d r η (fun h => capWeight ψ x₁ d h) h F := by
  have hFR : ∀ x : E3, R < ‖x‖ → F x = 0 := fun x hx' => hF x fun hm => by linarith [hm.1]
  unfold vecCapForm nVecCapForm6
  congr 1; funext z; congr 1
  by_cases hz : z ∈ lensCap x₁ d r η
  · congr 1; funext θ
    have hθ := norm_dir θ
    by_cases h0 : capWeight ψ x₁ d h z θ = 0
    · simp [nLaunch, h0]
    · have hs := capWeight_support hh hS h0
      rw [launch_euclid z hθ] at hs
      have hzR : ‖z‖ < R := hz.1.trans_lt hrR
      rw [launch_euclid3D, vecChordTransform_euclid_eq_chord6 DΦ hR hzR hθ
        (le_norm_add_smul hx hd hr₀ hρ hcl hz hθ hs) hFR, nLaunch,
        launchInv_of_mem (show ((z, (θ : E3)) : E3 × E3) ∈ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1
          from ⟨hcap hz, θ.2⟩)]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', householderCLM_apply, inner_smul_right,
        householderR_symm hθ]
  · simp [hF z hz, householderR]

end Form

/-! ## The bounds of `e^{2f} ⟨·,·⟩` from `f` -/

section Bounds

variable {f : E3 → ℝ}

/-- The derivative of the metric `e^{2f} ⟨·,·⟩`. -/
def confDg (f : E3 → ℝ) (x a b : E3) : E3 →L[ℝ] ℝ :=
  (2 * Real.exp (2 * f x) * ⟪a, b⟫_ℝ) • fderiv ℝ f x

theorem conformal_euclid_apply (z a b : E3) :
    conformalChange f euclid3D z a b = Real.exp (2 * f z) * ⟪a, b⟫_ℝ := by
  rw [conformalChange_apply, euclid3D, innerSL_apply_apply]

/-- A `C¹` factor that vanishes outside a ball is bounded, with a bounded derivative. -/
theorem exists_bounds_of_vanish (hf : ContDiff ℝ 1 f) {R : ℝ} (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∃ B₀ B₁ : ℝ, (∀ x, |f x| ≤ B₀) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B₁ := by
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => hf0 x (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)
  obtain ⟨B₀, hB₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B₁, hB₁⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  exact ⟨B₀, B₁, fun x => by rw [← Real.norm_eq_abs]; exact hB₀ x, hB₁⟩

/-- **The package bounds of `g₂ = e^{2f} ⟨·,·⟩` on every shell**, from bounds on `f` and on its
derivative: the metric lies between `e^{-2B₀} ⟨·,·⟩` and `e^{2B₀} ⟨·,·⟩`. -/
theorem collarMetricBounds_conformal_euclid (hf : ContDiff ℝ 1 f) {B₀ B₁ : ℝ}
    (hB₀ : ∀ x, |f x| ≤ B₀) (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (r₀ R : ℝ) :
    CollarMetricBounds (conformalChange f euclid3D) (confDg f) r₀ R (Real.exp (-2 * B₀))
      (Real.exp (2 * B₀)) (2 * Real.exp (2 * B₀) * B₁) := by
  refine ⟨fun x _ u w => ?_, ?_, fun x _ a b => ?_, fun x _ w => ?_, fun x _ w => ?_,
    fun x _ u v w => ?_⟩
  · rw [conformal_euclid_apply, conformal_euclid_apply, real_inner_comm]
  · have : Continuous (conformalChange f euclid3D) := by
      unfold conformalChange euclid3D
      exact ((continuous_const.mul hf.continuous).rexp).smul continuous_const
    exact this.continuousOn
  · have hd : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf.differentiable one_ne_zero x).hasFDerivAt
    have h := (((hd.const_mul 2).exp).mul_const ⟪a, b⟫_ℝ).hasFDerivWithinAt
      (s := Metric.closedBall (0 : E3) R)
    have e : (fun y => conformalChange f euclid3D y a b) =
        fun y => Real.exp (2 * f y) * ⟪a, b⟫_ℝ := funext fun y => conformal_euclid_apply y a b
    rw [e]
    convert h using 1
    ext v
    simp only [confDg, smul_apply, smul_eq_mul]
    ring
  · rw [conformal_euclid_apply, real_inner_self_eq_norm_sq]
    have : Real.exp (-2 * B₀) ≤ Real.exp (2 * f x) :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le (f x), hB₀ x])
    nlinarith [sq_nonneg ‖w‖]
  · rw [conformal_euclid_apply, real_inner_self_eq_norm_sq]
    have : Real.exp (2 * f x) ≤ Real.exp (2 * B₀) :=
      Real.exp_le_exp.2 (by linarith [le_abs_self (f x), hB₀ x])
    nlinarith [sq_nonneg ‖w‖]
  · have hE : Real.exp (2 * f x) ≤ Real.exp (2 * B₀) :=
      Real.exp_le_exp.2 (by linarith [le_abs_self (f x), hB₀ x])
    have hB := hB₁ x
    have hfw : |fderiv ℝ f x w| ≤ B₁ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have huv : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans hB
    simp only [confDg, smul_apply, smul_eq_mul, abs_mul, abs_two,
      abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (2 * f x) * |⟪u, v⟫_ℝ| * |fderiv ℝ f x w|
        ≤ 2 * Real.exp (2 * B₀) * (‖u‖ * ‖v‖) * (B₁ * ‖w‖) := by
          gcongr
      _ = 2 * Real.exp (2 * B₀) * B₁ * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- The extension hypotheses of the flow package hold for `g₁ = ⟨·,·⟩` and every `C²` factor. -/
theorem conformalC2Extension_euclid (hf : ContDiff ℝ 2 f) : ConformalC2Extension f euclid3D 1 where
  metric := contDiff_const
  lower := fun x w => by
    rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  factor := hf

end Bounds

/-! ## One cap for the flow of `e^{2f} ⟨·,·⟩` -/

section Cap

/-- The cap sits in any ball about its centre once its depth is small (`d = 1`). -/
theorem lensCap_subset_ball_of_le {p : E3} {r η ρ : ℝ} (hr : 0 < r) (hp : ‖p‖ = r)
    (hηr : η ≤ r) (hρ : 0 < ρ) (hηρ : η ≤ ρ ^ 2 / (4 * r)) : lensCap p 1 r η ⊆ ball p ρ := by
  intro z hz
  have h := lensCap_subset_ball one_pos hp (by linarith) hz
  have h4 : 4 * r * η ≤ ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hηρ; linarith
  rw [mem_ball, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le (by nlinarith)

/-- On a cap inside `ball p r`, the height `O(z + p)₂` is at least `r`. -/
theorem le_height {p : E3} {r η : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3}
    (hO : O p = r • EuclideanSpace.single 2 1) (hcap : lensCap p 1 r η ⊆ ball p r) :
    ∀ z ∈ lensCap p 1 r η, r ≤ O (z + (1 : ℝ) • p) 2 := by
  intro z hz
  have hzp : ‖z - p‖ < r := by simpa [dist_eq_norm] using hcap hz
  have e : z + (1 : ℝ) • p = (z - p) + (2 : ℝ) • p := by module
  have h2 : (O (z - p)) 2 ≤ ‖O (z - p)‖ := (le_abs_self _).trans
    (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (O (z - p)) 2)
  rw [LinearIsometryEquiv.norm_map] at h2
  have h3 : -‖z - p‖ ≤ (O (z - p)) 2 := by
    have := PiLp.norm_apply_le (O (z - p)) 2
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at this
    linarith [neg_abs_le ((O (z - p)) 2)]
  rw [e, map_add, map_smul, hO]
  have hs : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs]
  linarith

variable {f : E3 → ℝ} {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R' c₀' C' M' : ℝ}

/-- **#1600's cap estimate for the flow of `e^{2f} ⟨·,·⟩`**, at every point of every level strictly
inside the exit sphere `S_{R'}`, for every small enough depth, posed on the shell
`‖x‖ ≥ r_c - 2η` as the glue consumes it. The flow is the package's
`conformalChordFlowOfMetric`, built at `R'`. From the thin-cap `A4`: the flat primal bound and
duality of #1629, #1636's 6×6 error bound with half the flat constant, and the identity of the
forms above. -/
theorem vecLensCapCoercivity_conformal (hA4 : A4Statement) (hR' : 0 < R') (hc₀' : 0 < c₀')
    (hg₂ : CollarMetricBounds (conformalChange f euclid3D) Dg₂ r₀ R' c₀' C' M')
    (hE : ConformalC2Extension f euclid3D 1) (hf₄ : ContDiff ℝ 4 f) {r_c : ℝ} (hr : 0 < r_c)
    (hrR : r_c < R') {p : E3} (hp : ‖p‖ = r_c) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η, 0 < η ∧ η ≤ η₁ ∧ VecLensCapCoercivity euclid3D (fun _ _ _ => 0)
      (conformalChordFlowOfMetric hR' one_pos hc₀' euclid_collarMetricBounds hg₂ hE).DΦ₂
      (r_c - 2 * η) R' p 1 r_c η := by
  set Fl := conformalChordFlowOfMetric hR' one_pos hc₀' euclid_collarMetricBounds hg₂ hE
  -- the flat primal bound
  obtain ⟨S, κ, ψ, hS, hκ, hψ, hψe, hψb, hψ0, Hlow⟩ :=
    exists_capForm_lower_unif (R := R') (r := r_c) (d := 1) (η₀ := r_c) (lam := 1) hR' hrR.le hr
      one_pos (by linarith) (by nlinarith) one_pos
  have hχ : SlopeCut ψ S := ⟨hS, hψ.of_le (by simp), hψe, hψb, hψ0⟩
  obtain ⟨O, hO⟩ := exists_frame p
  rw [hp] at hO
  -- the 6×6 error bound with half the flat constant
  set ρJ := (R' - r_c) / 2 with hρJ
  have hρJ0 : 0 < ρJ := by rw [hρJ]; linarith
  have hRx : ‖p‖ + ρJ < R' := by rw [hp, hρJ]; linarith
  obtain ⟨ρ₀, hρ₀, Herr⟩ := chord_normalized6_error_le hA4 one_pos hR' one_pos hc₀'
    euclid_collarMetricBounds hg₂ hE contDiff_const hf₄ hRx hρJ0 hr hp one_pos le_rfl hO hχ
    (κ / 2) (by positivity)
  -- the depth
  set ρm := min ρ₀ (min r_c ρJ) with hρm
  have hρm0 : 0 < ρm := lt_min hρ₀ (lt_min hr hρJ0)
  set η := min η₁ (min (r_c / 2) (ρm ^ 2 / (4 * r_c))) with hηdef
  have hη : 0 < η := lt_min hη₁ (lt_min (by linarith) (by positivity))
  have hη2 : η ≤ r_c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcapB : lensCap p 1 r_c η ⊆ ball p ρm :=
    lensCap_subset_ball_of_le hr hp (by linarith) hρm0
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcap0 : lensCap p 1 r_c η ⊆ ball p ρ₀ := hcapB.trans (ball_subset_ball (min_le_left _ _))
  have hcapJ : lensCap p 1 r_c η ⊆ closedBall p ρJ := hcapB.trans
    ((ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans ball_subset_closedBall)
  have hlens₁ := le_height hO (hcapB.trans (ball_subset_ball
    ((min_le_right _ _).trans (min_le_left _ _))))
  -- the constants
  set r₀' := r_c - 2 * η with hr₀'
  have hr₀'0 : 0 ≤ r₀' := by rw [hr₀']; linarith
  obtain ⟨h₀a, hh₀a, hh₀a1, hcl, Hprim⟩ :=
    Hlow p O hp hO η ⟨hη.le, by linarith⟩ r₀' hr₀'0 (by rw [hr₀']; linarith)
  obtain ⟨K, hK, Hdual⟩ := exists_vec_cap_duality (lam := 1) one_pos hr hr hp zero_le_one hlens₁
  obtain ⟨h₀b, hh₀b, Herr'⟩ := Herr η hη hcap0
  have hM : LaunchSmooth6 Fl.DΦ₂ R' p ρJ :=
    chord_launchSmooth6 hR' one_pos hc₀' euclid_collarMetricBounds hg₂ hE contDiff_const hf₄ hRx
  obtain ⟨Ci, -, hCi⟩ := exists_norm_launchInv_le hM
  have hρ : 0 ≤ (1 + 1) * r_c - η := by linarith
  refine ⟨η, hη, min_le_left _ _, S, Ci, min h₀a h₀b, κ / 2 / (3 * K), 1,
    nLaunch Fl.DΦ₂ R' p ρJ ψ 1, lt_min hh₀a hh₀b, by positivity, norm_nLaunch_le hψb hCi 1,
    fun h hh z _ θ hL => ?_, fun h hh F hFm ⟨m, hm⟩ hF φ hφ hφc => ?_⟩
  · -- the weights live on small slopes
    have h0 : capWeight ψ p 1 h z θ ≠ 0 := fun h0 => hL (by
      rw [nLaunch, h0]; refine ContinuousLinearMap.ext fun q => ?_
      rw [zero_apply]; exact zero_smul ℝ _)
    have hs := capWeight_support hh.1 hψ0 h0
    rw [launch_euclid z (norm_dir θ)] at hs
    rw [launch_euclid3D]
    exact hs
  · -- the bound
    have hha : h ∈ Ioo 0 h₀a := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    have hhb : h ∈ Ioo 0 h₀b := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
    have hQ := vecCapForm_eq_nVecCapForm6 (DΦ := Fl.DΦ₂) (ρ := ρJ) (ψ := ψ) hR' hrR hp
      zero_le_one hr₀'0 hρ (hcl h hha) hh.1 hψ0 hcapJ hF
    have hws : ∀ z, F z ≠ 0 → z ∈ closedBall p ρJ := fun z hz => by
      by_contra hc; exact hz (hF z fun hl => hc (hcapJ hl))
    have hwr : ∀ z, r_c < ‖z‖ → F z = 0 := fun z hz =>
      hF z fun hc => absurd hc.1 (not_le.2 hz)
    have hflat : nVecCapForm6 flatWeight R' p 1 r_c η (fun h => capWeight ψ p 1 h) h F =
        ∑ i, capForm euclidG euclidDg r₀' R' p 1 r_c η (fun h => capWeight ψ p 1 h) h
          (fun z => F z i) := by
      rw [nVecCapForm6_flat hRx hFm hm hws hwr, wVecCapForm_flat hh.1 hR' hrR.le hp zero_le_one
        hr₀'0 hρ (hcl h hha) (fun z _ θ hθ => capWeight_support hh.1 hψ0 hθ)
        (measurable_capWeight hψ.continuous h) zero_le_one
        (fun z θ => abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2) _) hFm hm hF]
      rfl
    have hcf : ∀ i : Fin 3, CapFn p 1 r_c η fun z => F z i := fun i =>
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hFm,
        ⟨m, fun z => by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F z) i).trans (hm z)⟩,
        fun z hz => show F z i = 0 by rw [hF z hz]; rfl⟩
    have hprim0 : κ * ∑ i, capHalfNorm 1 O p 1 ((1 + 1) * r_c - η) h (fun z => F z i) ≤
        (h ^ 3)⁻¹ * nVecCapForm6 flatWeight R' p 1 r_c η (fun h => capWeight ψ p 1 h) h F := by
      rw [hflat, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Hprim h hha _ (hcf i)
    have herr := Herr' h hhb r_c hr hlens₁ F m hFm hm hF
    set Qc := nVecCapForm6 Fl.DΦ₂ R' p 1 r_c η (fun h => capWeight ψ p 1 h) h F
    set Qf := nVecCapForm6 flatWeight R' p 1 r_c η (fun h => capWeight ψ p 1 h) h F
    set N := ∑ i, capHalfNorm 1 O p 1 ((1 + 1) * r_c - η) h (fun z => F z i)
    have hprim : κ / 2 * N ≤ (h ^ 3)⁻¹ * Qc := by
      have h1 := (abs_le.1 herr).1
      rw [mul_sub] at h1
      linarith
    have hP : 0 ≤ (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    have hd := Hdual h hh.1 (hha.2.le.trans hh₀a1) F hFm ⟨m, hm⟩ hF φ hφ hφc
    have key := vec_dual_of_primal (by positivity : 0 < κ / 2) hK hh.1 hP hd hprim
    rw [pow_one, hQ]
    exact key

end Cap

/-! ## The flat conformal theorem -/

section Rigidity

variable {f : E3 → ℝ} {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' c₀' C' M' : ℝ}

/-- **V6a for the flow of `e^{2f} ⟨·,·⟩`**: at every point of every level of the outer shell, the
open set of positive cap depth on which #1600's one-cap argument gives a vanishing gradient. -/
theorem perCapVanishing_conformal (hA4 : A4Statement) (hr₀ : 0 < r₀) (hR' : 0 < R')
    (hc₀' : 0 < c₀') (hg₂ : CollarMetricBounds (conformalChange f euclid3D) Dg₂ r₀ R' c₀' C' M')
    (hE : ConformalC2Extension f euclid3D 1) (hf₄ : ContDiff ℝ 4 f) {r_c : ℝ}
    (hr_c : r_c ∈ Ioc r₀ R) (hRR' : R < R') {p : E3} (hp : ‖p‖ = r_c) :
    ∃ (δ : ℝ) (U : Set E3), 0 < δ ∧ δ ≤ r_c - r₀ ∧ IsOpen U ∧ p ∈ U ∧
      PerCapVanishing euclid3D (fun _ _ _ => 0)
        (conformalChordFlowOfMetric hR' one_pos hc₀' euclid_collarMetricBounds hg₂ hE).DΦ₂
        r₀ R' r_c δ U := by
  set Fl := conformalChordFlowOfMetric hR' one_pos hc₀' euclid_collarMetricBounds hg₂ hE
  have hr : 0 < r_c := hr₀.trans hr_c.1
  have hrR' : r_c < R' := hr_c.2.trans_lt hRR'
  obtain ⟨η, hη, hη₁, hco⟩ := vecLensCapCoercivity_conformal hA4 hR' hc₀' hg₂ hE hf₄ hr hrR' hp
    (η₁ := (r_c - r₀) / 2) (by linarith [hr_c.1])
  obtain ⟨K, hK0, hK⟩ := weightBoundedOnChords_of_flow Fl one_pos
    (euclid_collarMetricBounds (r₀ := r₀) (R := R'))
    ((1 + 1) * R' / √(convexConst 1 1 0 ((1 + 1) * R')))
  refine ⟨2 * η, {z | 0 < capDepth p 1 r_c η z}, by linarith, by linarith, ?_,
    capDepth_self_pos zero_le_one hp hη (by linarith [hr_c.1]), ?_⟩
  · exact isOpen_lt continuous_const (by unfold capDepth; fun_prop)
  · intro f' w hf hf0 hw hdata z hz hzr
    exact grad_eq_zero_of_vecLensCapCoercivity hr₀.le one_pos one_pos le_rfl
      euclid_collarMetricBounds hK hK0 hrR'.le zero_le_one hη (by linarith) (by norm_num) hp hco
      hf hf0 hw hdata z hz hzr

/-- **Flat conformal outer-shell rigidity, from the thin-cap `A4`.** For `g₁ = ⟨·,·⟩` and
`g₂ = e^{2f} ⟨·,·⟩` with `f ∈ C⁴` vanishing outside the ball of radius `R`, if the two metrics have
the same lens data on the outer sphere `S_R` (every unit `g₁`-chord of the shell `r₀ ≤ ‖x‖ ≤ R`
with both ends on `S_R` has a `g₂`-chord with the same ends and end velocities), then `f = 0` on
the shell. Every package hypothesis of the curved line (#1641's `V7Statement`) is discharged
here: the exit sphere is `S_{R+1}`, the bounds of `g₂` come from `f`, and the flow is the package's
`conformalChordFlowOfMetric`. -/
theorem flat_conformal_rigidity_of_A4 (hA4 : A4Statement) (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f)
      r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨B₀, B₁, hB₀, hB₁⟩ := exists_bounds_of_vanish hf1 hf0
  have hR' : 0 < R + 1 := by linarith
  have hRR' : R < R + 1 := by linarith
  have hg₂ := collarMetricBounds_conformal_euclid hf1 hB₀ hB₁ r₀ (R + 1)
  have hE := conformalC2Extension_euclid (hf.of_le (by norm_num))
  set Fl := conformalChordFlowOfMetric hR' one_pos (Real.exp_pos _) euclid_collarMetricBounds hg₂ hE
  have hCGI : CollarGradInjectivityExit euclid3D (fun _ _ _ => 0) Fl.DΦ₂ r₀ R (R + 1) :=
    VecThinCapGlue3D.v6 euclid3D (fun _ _ _ => 0) Fl.DΦ₂ r₀ R (R + 1) hr₀ hrR hRR'.le
      fun r_c hr_c p hp => perCapVanishing_conformal hA4 hr₀ hR' (Real.exp_pos _) hg₂ hE hf hr_c
        hRR' hp
  exact VecThinCapRigidityExit3D.v7 f euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0)
    (confDg f) r₀ R (R + 1) 1 1 0 _ _ _ hr₀ hrR hRR' one_pos euclid_collarMetricBounds hg₂
    (by norm_num) rfl hf1 hf0 Fl hdata hCGI

/-- **Flat conformal outer-shell rigidity** (unconditional): `flat_conformal_rigidity_of_A4` with
the thin-cap `A4` of `ThinCapDifferenceKernel3D`. -/
theorem flat_conformal_rigidity (hr₀ : 0 < r₀) (hrR : r₀ < R) (hf : ContDiff ℝ 4 f)
    (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData euclid3D (conformalChange f euclid3D) (fun _ _ _ => 0) (confDg f)
      r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  flat_conformal_rigidity_of_A4 ThinCapDifferenceKernel3D.a4 hr₀ hrR hf hf0 hdata

end Rigidity

/-! ## A conformal factor that is not zero on the shell -/

section Bump

/-- #1636's bump vanishes outside the unit ball (its support is the ball of radius `1/8` about a
point of norm `3/4`). -/
theorem bumpF_eq_zero_of_le {z : E3} (hz : 1 ≤ ‖z‖) : bumpF z = 0 := by
  refine ContDiffBump.zero_of_le_dist _ ?_
  change (1 / 8 : ℝ) ≤ dist z bumpC
  have := norm_sub_norm_le z bumpC
  rw [norm_bumpC] at this
  rw [dist_eq_norm]
  linarith

/-- **The instance with `f ≠ 0`.** For #1636's bump `f`, which is `C^∞`, vanishes outside the unit
ball and is not zero on the shell `1/2 ≤ ‖z‖ ≤ 1`, all hypotheses of `flat_conformal_rigidity`
except the data hold, so the metric `e^{2f} ⟨·,·⟩` does not have the lens data of `⟨·,·⟩` on the
unit sphere. -/
theorem bump_not_sameShellLensData :
    ¬ SameShellLensData euclid3D (conformalChange bumpF euclid3D) (fun _ _ _ => 0) (confDg bumpF)
      (1 / 2) 1 := fun h => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  exact hne (flat_conformal_rigidity (by norm_num) (by norm_num) contDiff_bumpF
    (fun z hz => bumpF_eq_zero_of_le hz) h x hx)

end Bump

end MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D
