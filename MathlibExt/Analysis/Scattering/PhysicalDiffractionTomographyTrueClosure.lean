/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
public import MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D
public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
public import MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D
public import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
public import MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
public import MathlibExt.Analysis.Scattering.ElementaryConstants2D
public import MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
public import MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
public import MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
public import MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
public import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
public import MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent

/-!
# True closure of physical diffraction tomography: version 4 and Track AF

`PhysicalDiffractionTomographyMasterClosureV4` (#865) joined the physical diffraction tomography
results through Track AD into one capstone. The twelve rungs of Track AF (thirteen modules) have
landed since (#870, #873-#877, #879, #881, #883-#886); this module folds their headline results
in. It is pure assembly, built the same way as version 4: every clause is
`type_of% (theorem applied to the shared configuration)`, so it cannot drift from the theorem it
cites, and the proof is the list of those theorems.

The shared configuration and the hypotheses are exactly those of the version-4 closure
(`physical_diffraction_tomography_master_closure_v4`). The 3D clauses are specialised to
`k, X3, R3_rad` (and to the box side `L3` where the cited result takes one), the 2D clauses to
the wavenumber `k2`; every other parameter of a cited result stays quantified in its clause. The
two abstract AF5a clauses are stated at the universe levels `u, v` of this declaration.

## Clauses

1. The whole version-4 closure (which contains versions 3 and 2, the physical master theorem and
   Track AD), as `type_of%` of `physical_diffraction_tomography_master_closure_v4`.

Weighted-`L²` admissibility in 3D (#879, AF1a, `NoisyReconstructionL2Admissible3D`):

2. `norm_dataReconL2_sub_fourier_le_omega`: with the approximate `h`-solution in the face-weighted
   class `L²(B_Ξ, w_i dξ)`, the error of `dataReconL2` is at most the NS-5c modulus `ω(δ)`.
3. `tendsto_dataReconL2_sub_fourier`: that error tends to `0` as `δ → 0⁺` (cutoff cubes
   `a > 10R`).

Choice-free grid Tikhonov solver in 3D (#883, AF1b, `NoisyReconstructionChoiceFree3D`):

4. `exists_norm_dataReconChoiceFree_sub_fourier_le`: at fixed `δ`, on every grid finer than some
   `n₀`, `|dataReconChoiceFree(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ 48 · reconErrBound(…)`.
5. `tendsto_dataReconChoiceFree_sub_fourier`: for every `γ > 0` and all small `δ > 0`, the error
   is `≤ γ` on every grid finer than some `n₀(δ)`.

Choice-free spatial contrast inversion in `L²(ℝ³)` (#885, AF2, `SpatialL2ContrastInversion3D`):

6. `tendsto_spatialReconChoiceFree_sub`: under an `H^α` bound on `1_X η`, for every `γ > 0` and
   all small `δ > 0`, `(∫ ‖u_rec - 1_X η‖²)^{1/2} ≤ γ` for `n ≥ n₀(δ)`.
7. `tendsto_eLpNorm_spatialReconChoiceFree_sub`: the same for `eLpNorm (u_rec - 1_X η) 2`.

Choice-free cap-to-sphere continuation (#884, AF3a, `ChoiceFreeCapContinuation3D`):

8. `capContinueChoiceFree_congr`: the continuation map reads the data only on the caps
   `C₁ × C₂` (at finitely many samples there).
9. `capContinue_capstone`: the continued datum is jointly continuous, reads only the caps, is
   within `capContinueRate δ` of the far field on `S² × S²`, and `capContinueRate δ → 0`.

Choice-free limited-aperture reconstruction (#886, AF3b, `ChoiceFreeLimitedApertureRecon3D`):

10. `capSpatialReconChoiceFree_congr`: the spatial reconstruction reads the data only on
    `C₁ × C₂`.
11. `choiceFree_limitedAperture_capstone`: cap locality, pointwise convergence to
    `𝓕(1_X η)(ξ₀/2π)` and spatial `L²(ℝ³)` convergence, from noisy open-cap data alone.

Elementary closed-form 2D constants (#874, AF4a, `SmoothRadialCutoff2D`,
`ElementaryConstants2D`, at the 2D wavenumber `k2`):

12. `norm_lsResolvent2D_le_elem`: `‖(1 - V_k η)⁻¹‖ ≤ elemResolventBound2D k R M` for passive
    contrasts with `|η| ≤ M`.
13. `shellM₁2D_le_elem`: the gradient supremum of the explicit `C^∞` shell cutoff is at most the
    closed form `elemShellM₁2D ρ`.
14. `shellM₂2D_le_elem`: its Laplacian supremum is at most `elemShellM₂2D ρ`.
15. `integral_norm_sq_sub_le_log_rate_elementary`: full-aperture 2D noisy log stability with a
    closed-form constant and noise level.
16. `integral_norm_sq_sub_le_log_of_arcs_elementary`: the same from two open arcs of `S¹`.

Data-only noisy reconstruction in 2D (#873, AF4b, `NoisyDataReconstruction2D`, at `k2`):

17. `integral_norm_sq_recon2D_sub_le`: for `η` supported in `D_{ρ₀}`, `ρ₀ < ρ`, and data within
    `δ` of its far field on `S¹ × S¹`,
    `∫ |recon2D δ A - η|² ≤ explicitStabilityConst2D (2L) (2M) (log (3δ)⁻¹)^{-1/22}`.
18. `integral_norm_sq_recon2DArcs_sub_le`: the same from data on two open arcs only.
19. `tendsto_reconRate`: `C (log (3δ)⁻¹)^{-1/22} → 0` as `δ → 0⁺`.

Abstract Mandache metric-entropy optimality (#870, AF5a, `MandacheMetricEntropyOptimality`):

20. `mandache_entropy_log_minimax_lower_bound`: for any forward map `F : E → Y` of pseudometric
    spaces, an `exp(c₁ n^p)` packing at separation `c₂ n^{-α}` and an `exp(C₃ (log (C₄/δ))^q)`
    covering give a logarithmic minimax lower bound for every reconstruction map.
21. `mandache_entropy_rules_out_every_holder_rate`: under the same hypotheses no reconstruction
    map has a Hölder rate `C δ^γ`, `γ > 0`.

Nonlinear physical Mandache optimality in 3D (#875, AF5b, `NonlinearMandacheOptimality3D`):

22. `nonlinear_mandache_log_lower_bound_3D`: on the `Cᵐ` ball `smoothClass X m M` there are two
    contrasts with nonlinear far fields `δ`-close on `S² × S²` and `L²` distance at least
    `c (log (C/δ))^{-7m/3}`; every reconstruction map from data on any direction sets errs by
    half that.
23. `nonlinear_no_holder_from_directions_3D`: no Hölder stability estimate holds on that class,
    for data on any direction sets `C₁ × C₂` (caps included).
24. `nonlinear_no_holder_reconstruction_3D`: no reconstruction map from such data has a Hölder
    rate.

Nonlinear physical Mandache optimality in 2D (#876, AF5c, `MandacheNonlinearOptimality2D`, at
`k2`):

25. `mandache2D_log_lower_bound`: on the #854 class there are two contrasts with far fields
    `δ`-close on `S¹ × S¹` and `L²` distance at least `mandacheConst2D (log (C₄/δ))^{-5/2}`;
    every reconstruction map errs by half that.
26. `mandache2D_no_holder`: no Hölder stability `(∫ |η₁ - η₂|²)^{1/2} ≤ C δ^γ`, `γ > 0`.
27. `mandache2D_arcs_log_lower_bound`: the lower bound of clause 25 from data on open arcs.
28. `mandache2D_arcs_no_holder`: clause 26 from data on open arcs.
29. `logType_sharp2D`: on the same class, the #854 upper bound `C (log 1/δ)^{-1/22}` and the lower
    bound `c² (log (C₄/δ))^{-5}` for `∫ |η₁ - η₂|²`: logarithmic stability is optimal in type.

Active media at every non-resonant `k > 0` (#877, AF6, `ActiveNonResonantStabilityRecon3D`):

30. `noisy_dataOnly_active_3D`: for any sign of `Im η`, with `1 - V_k η` invertible and
    `‖(1 - V_k η)⁻¹‖ ≤ Λ`, the data-only map `dataReconOf` is within `ω_Λ(δ)`, and
    `ω_Λ(δ) → 0`.
31. `noisy_dataOnly_active_ball`: for `k` outside the real resonance set of `η₀`, the same
    uniformly on the `L^∞`-ball of radius `ballRadius` around `η₀`, with
    `Λ = 2 ‖(1 - V_k η₀)⁻¹‖`.
32. `noisy_dataOnly_damped_3D`: for `Im η ≥ γ > 0` a.e., the same with the closed form
    `Λ = dampedResolventBound k R M γ = 2 + 2 k⁴ R⁴ M³ / (3γ)`.

Sobolev-scaling stability exponents (#881, AF7, `SobolevScalingStabilityExponent`):

33. `integral_weighted_fourier_sub_le_full2D`: in the 2D `H^α` class at `k2`, for `0 ≤ s ≤ α`,
    `∫ ‖ζ‖^{2s} ‖𝓕(η₁ - η₂) ζ‖² ≤ C (log 1/δ)^{-2θ(1 - s/α)}` from full-aperture data,
    `θ = theta2D = 1/44`.
34. `integral_weighted_fourier_sub_le_arcs2D`: the same from data on two open arcs.
35. `integral_weighted_fourier_sub_le_full3D`: the 3D form at `(k, X3, R3_rad, L3)`, with
    `θ = rateExponent α γ = 2α/((2α+3)(1+γ)²)`.
36. `sobolevLogStabilityBound_full2D`: the 2D full-aperture `L²` bound in the common
    `SobolevLogStabilityBound` shape, exponent `theta2D`.
37. `sobolevLogStabilityBound_arcs2D`: the same from two open arcs.
38. `sobolevLogStabilityBound_full3D`: the 3D full-aperture `L²` bound, exponent
    `rateExponent α γ`.
39. `sobolevLogStabilityBound_caps3D`: the same from two open caps.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays
open. Clause 1 keeps every limitation listed in the version-4 closure. From Track AF:

* clauses 2-3 (AF1a) hold in the face-weighted space `L²(B_Ξ, w_i dξ)`, not in the Lebesgue
  space `L²(B_Ξ)`, which the upstream bounds on `K_i` do not control; `dataReconL2` still
  selects its `h`-solution by choice;
* clauses 4-7 and 10-11 (AF1b, AF2, AF3b): the grid size `n₀` comes from uniform continuity and
  depends on `η`, and "all small `δ`" is not explicit, so there is no rate in `n` or in `δ`; the
  `H^α` bound is a hypothesis; "choice-free" means no data-dependent selection: the definitions
  still reach a choice operator through Mathlib's foundations and through the CGO frame
  `cgoFrame ξ₀`, which depends only on `ξ₀`;
* clauses 8-9 (AF3a): the fit is an exhaustive search over an explicit net, not a practical
  solver, and `capContinueRate` is a very slow Hölder-type rate with exponent `κ₁κ₂`;
* clauses 12-16 (AF4a): the closed forms are upper bounds for the named constants of #854 and
  #861, with no claim of sharpness; the exponent stays `1/22`;
* clauses 17-19 (AF4b): the class needs strict interior support `ρ₀ < ρ`; the bound uses the
  named constants `explicitStabilityConst2D`, `arcStabilityConst2D` at `(2L, 2M)`, and composing
  it with the AF4a closed forms is not done; the first-fit search over the enumerated family is
  not claimed to be efficient;
* clauses 22-24 (AF5b): the class is a `Cᵐ` ball, not an `H^α` ball; the exponent `-7m/3` is not
  sharp; `bumpConst m` is not explicit;
* clauses 25-29 (AF5c): the covering uses Taylor (monomial) modes, entropy exponent `5`; the
  exponents do not match (lower `-5/2` against upper `-1/44` for the `L²` norm, that is `-5`
  against `-1/22` for its square), so only the logarithmic type is shown optimal;
* clauses 30-32 (AF6): the data-only map is the choice-based #849 map run at the inflated mass
  `M_Λ ≥ M`, and `ω_Λ` is not optimal; the radius of the ball in clause 31 is explicit in
  `Λ₀ = ‖(1 - V_k η₀)⁻¹‖`, but `Λ₀` has no explicit bound at an active non-resonant `(k, η₀)`,
  and the upstream frequency neighbourhood is only qualitative; the damped bound blows up as
  `γ → 0⁺`;
* clauses 33-39 (AF7): the 2D `L²` exponent is the fixed Bukhgeim exponent `1/22` (`1/44` for
  the norm) for every `α`; only the `Ḣ^s` exponents scale with `α`; the 3D limited-aperture
  `Ḣ^s` form is not stated.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
  (physical_diffraction_tomography_master_closure_v4)

/-- **TRUE CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY.** Same configuration and hypotheses as
`physical_diffraction_tomography_master_closure_v4`. Clause 1 is the whole version-4 closure;
clauses 2-39 are the headline results of Track AF: weighted-`L²` admissibility (AF1a, #879),
the choice-free Tikhonov solver (AF1b, #883), spatial `L²(ℝ³)` inversion (AF2, #885), cap
continuation (AF3a, #884), limited-aperture reconstruction (AF3b, #886), elementary 2D
constants (AF4a, #874), 2D data-only reconstruction (AF4b, #873), abstract, 3D and 2D Mandache
optimality (AF5a-c, #870, #875, #876), active non-resonant media (AF6, #877) and
Sobolev-scaling exponents (AF7, #881). Each clause is the statement of the landed result it
cites, specialised to this configuration. -/
theorem physical_diffraction_tomography_true_closure
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. The version-4 grand master closure, all its clauses (#865)
    type_of% (physical_diffraction_tomography_master_closure_v4
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. AF1a: face-weighted L² admissible reconstruction within ω(δ) (#879)
    type_of%
      (@NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 3. AF1a: the weighted-L² reconstruction error tends to 0 (#879)
    type_of%
      (@NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 4. AF1b: choice-free grid Tikhonov solver, fixed δ (#883)
    type_of%
      (@NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 5. AF1b: choice-free grid Tikhonov solver, convergence (#883)
    type_of%
      (@NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 6. AF2: choice-free spatial L²(ℝ³) inversion, integral form (#885)
    type_of%
      (@SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub
        k hk X3 hX3 R3_rad hR3 hX3sub) ∧
    -- 7. AF2: choice-free spatial L²(ℝ³) inversion, eLpNorm form (#885)
    type_of%
      (@SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub
        k hk X3 hX3 R3_rad hR3 hX3sub) ∧
    -- 8. AF3a: the choice-free continuation reads only the cap samples (#884)
    type_of% (@ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr k R3_rad) ∧
    -- 9. AF3a: cap continuation capstone (#884)
    type_of%
      (@ChoiceFreeCapContinuation3D.capContinue_capstone X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 10. AF3b: the spatial cap reconstruction reads the data only on the caps (#886)
    (∀ (a M : ℝ), type_of%
      (@ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr
        k a R3_rad hR3 M X3)) ∧
    -- 11. AF3b: choice-free limited-aperture capstone (#886)
    type_of%
      (@ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 12. AF4a: elementary 2D resolvent bound (#874)
    type_of% (@ElementaryConstants2D.norm_lsResolvent2D_le_elem k2 hk2) ∧
    -- 13. AF4a: elementary bound on the cutoff gradient supremum (#874)
    type_of% @NoisyDualRungeDisc2D.shellM₁2D_le_elem ∧
    -- 14. AF4a: elementary bound on the cutoff Laplacian supremum (#874)
    type_of% @NoisyDualRungeDisc2D.shellM₂2D_le_elem ∧
    -- 15. AF4a: 2D full-aperture log stability, elementary constants (#874)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary k2 ρ hk2)) ∧
    -- 16. AF4a: 2D open-arc log stability, elementary constants (#874)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary k2 ρ hk2)) ∧
    -- 17. AF4b: 2D data-only noisy reconstruction, full aperture (#873)
    (∀ {ρ : ℝ}, type_of%
      (@NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le k2 ρ hk2)) ∧
    -- 18. AF4b: 2D data-only noisy reconstruction, two open arcs (#873)
    (∀ {ρ : ℝ}, type_of%
      (@NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le k2 ρ hk2)) ∧
    -- 19. AF4b: the 2D reconstruction rate tends to 0 (#873)
    type_of% @NoisyDataReconstruction2D.tendsto_reconRate ∧
    -- 20. AF5a: abstract Mandache log minimax lower bound (#870)
    type_of% @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound.{u, v} ∧
    -- 21. AF5a: abstract Mandache, no Hölder rate for any reconstruction map (#870)
    type_of%
      @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate.{u, v} ∧
    -- 22. AF5b: 3D nonlinear Mandache log lower bound (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 23. AF5b: 3D nonlinear, no Hölder stability from any direction sets (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 24. AF5b: 3D nonlinear, no Hölder reconstruction map (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 25. AF5c: 2D nonlinear Mandache log lower bound, full aperture (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_log_lower_bound k2 ρ hk2)) ∧
    -- 26. AF5c: 2D nonlinear, no Hölder stability, full aperture (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_no_holder k2 ρ hk2)) ∧
    -- 27. AF5c: 2D nonlinear Mandache log lower bound, open arcs (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound k2 ρ hk2)) ∧
    -- 28. AF5c: 2D nonlinear, no Hölder stability, open arcs (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder k2 ρ hk2)) ∧
    -- 29. AF5c: 2D logarithmic stability is optimal in type (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.logType_sharp2D k2 ρ hk2)) ∧
    -- 30. AF6: active data-only reconstruction at every non-resonant k > 0 (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 31. AF6: uniform on the L^∞-ball around a non-resonant contrast (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 32. AF6: strictly damped media, closed-form resolvent bound (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 33. AF7: 2D Ḣ^s stability, full aperture (#881)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D
        ρ L M α S_H η₁ η₂ k2 hk2)) ∧
    -- 34. AF7: 2D Ḣ^s stability, two open arcs (#881)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D
        ρ L M α S_H η₁ η₂ k2 hk2)) ∧
    -- 35. AF7: 3D Ḣ^s stability, full aperture (#881)
    type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 36. AF7: 2D log-type L² bound, full aperture (#881)
    (∀ {ρ : ℝ}, type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D ρ k2 hk2)) ∧
    -- 37. AF7: 2D log-type L² bound, two open arcs (#881)
    (∀ {ρ : ℝ}, type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D ρ k2 hk2)) ∧
    -- 38. AF7: 3D log-type L² bound, full aperture (#881)
    type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 39. AF7: 3D log-type L² bound, two open caps (#881)
    type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) :=
  ⟨physical_diffraction_tomography_master_closure_v4
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    @NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub
      k hk X3 hX3 R3_rad hR3 hX3sub,
    @SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub
      k hk X3 hX3 R3_rad hR3 hX3sub,
    @ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr k R3_rad,
    @ChoiceFreeCapContinuation3D.capContinue_capstone X3 k hk hX3 R3_rad hR3 hX3sub,
    fun a M =>
      @ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr
        k a R3_rad hR3 M X3,
    @ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @ElementaryConstants2D.norm_lsResolvent2D_le_elem k2 hk2,
    @NoisyDualRungeDisc2D.shellM₁2D_le_elem,
    @NoisyDualRungeDisc2D.shellM₂2D_le_elem,
    fun {ρ} =>
      @ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary k2 ρ hk2,
    fun {ρ} =>
      @ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary k2 ρ hk2,
    fun {ρ} => @NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le k2 ρ hk2,
    fun {ρ} => @NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le k2 ρ hk2,
    @NoisyDataReconstruction2D.tendsto_reconRate,
    @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound.{u, v},
    @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate.{u, v},
    @NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_log_lower_bound k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_no_holder k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.logType_sharp2D k2 ρ hk2,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {ρ L M α S_H η₁ η₂} =>
      @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D
        ρ L M α S_H η₁ η₂ k2 hk2,
    fun {ρ L M α S_H η₁ η₂} =>
      @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D
        ρ L M α S_H η₁ η₂ k2 hk2,
    @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    fun {ρ} => @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D ρ k2 hk2,
    fun {ρ} => @SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D ρ k2 hk2,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
