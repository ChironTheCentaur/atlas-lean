/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D
public import MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

/-! # Joint stability of the linearized Randers X-ray transform on a shell

`CurvedHerglotzLinearizedRandersRigidity3D` (D13, atlas-lean #1484) proves that the linearized
Randers–Finsler X-ray transform `I_R(h, A) = I₂ h + I₁ A` (D13's `randersLinearizedXRay`; the
first variation of `randersLen` is this up to the factor `½` on `h`) on a curved Herglotz ball in
`ℝ³`
determines the pair `(h, A)` modulo `(L_v g₀, du)`. This file proves the quantitative version on
the outer shell `r₀ ≤ ‖x‖ ≤ R`: SMALL `I_R` data on the minimizing curves that stay in the shell
makes `h` close to `L_v g₀` and `A` close to an exact form there.

## Main results

* `randers_data_split`: orientation reversal (D13's `reverseCurve`) keeps a curve minimizing and
  inside the shell, `I₂` is even and `I₁` is odd under it, so a bound `D` on `I_R` over all such
  curves bounds `I₂ h = (I_R(c) + I_R(c̄))/2` and `I₁ A = (I_R(c) - I_R(c̄))/2` by `D` each.
* `curved_herglotz_randers_joint_shell_stability_3D`: with `m = min(ρ(r₀)², ρ(r₀))`, data
  `|I_R(h, A)| ≤ m δ` gives both conclusions at once: B1b of
  `CurvedHerglotzSym2TensorXRayStability3D` for `h` (`|h - L_v g₀| ≤ ε n⁴ ‖x‖²`, D9's gauge `v`)
  and D16f's shell theorem for `A` (`‖A - du‖ ≤ ε n² ‖x‖`, the shell gauge), each under its own
  size hypotheses on the gauged part.
* `randers_joint_shell_example_3D`: a witness in the homogeneous ball with BOTH parts non-zero:
  `h = tanMetric ε` and the constant form `A ≡ t a`.

## What it does not claim

No rate: the modulus is a uniform ε–δ one, as in both halves (logarithmic on paper, not
formalized). The size hypotheses sit on the gauged parts and cost derivatives (about `C^{2,1}` for
`h`, one angular derivative for `A`). The data is the linearized operator only; nothing is
claimed about the nonlinear Randers lens or boundary rigidity problem.

The background has no magnetic field (`α = 0`), where orientation reversal decouples `h` and
`A` exactly; the coupled magnetic case is not covered. On paper: Dairbekov–Paternain–Stefanov–
Uhlmann, "The boundary rigidity problem in the presence of a magnetic field", Adv. Math. 216 (2007)
535–609 (arXiv math/0611788), prove s-injectivity of the magnetic ray transform on pairs for
simple magnetic systems under curvature/field bounds and for a generic class including the
real-analytic ones, and stability `‖f^s‖_{L²} ≤ C ‖N f‖_{H̃²}` given s-injectivity (their
Thm 4.3(b)); their §1.2 contrasts the decoupled `α = 0` case treated here. For `α = 0` the two
halves are Stefanov–Uhlmann 2004 / Stefanov–Uhlmann–Vasy 2018 (tensors) and Anikonov–Romanov 1997
(1-forms). This is a Lean formalization of the radial Herglotz shell case, built on D13
(Carbon, #1484), D9 (Carbon, #1483), D16f (#1498) and D16g (#1500). -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonRadialXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- The reversed curve stays in the shell when the curve does. -/
theorem reverseCurve_in_shell {R r₀ : ℝ} {x y : V} {c : AdmissibleRadialCurve R x y}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖(reverseCurve c).γ t‖ := fun t ht =>
  hc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit [CompleteSpace V] in
/-- **Even/odd split of the data.** A bound `D` on the linearized Randers data over all
minimizing curves that stay in the shell bounds the `I₂` and the `I₁` data by `D` each. -/
theorem randers_data_split {n : ℝ → ℝ} {R r₀ D : ℝ} {h : V → V →L[ℝ] V →L[ℝ] ℝ} {A : V → V}
    (hdata : ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |randersLinearizedXRay n h A c.γ c.γ'| ≤ D) :
    ∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
      ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
        |sym2TensorXRayIntegral n h c.γ c.γ'| ≤ D ∧ |oneFormXRayIntegral A c.γ c.γ'| ≤ D := by
  intro x hx y hy c hmin hc
  have h1 := abs_le.1 (hdata x hx y hy c hmin hc)
  have h2 := abs_le.1 (hdata y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
    (reverseCurve_in_shell hc))
  simp only [randersLinearizedXRay, sym2TensorXRayIntegral_reverse,
    oneFormXRayIntegral_reverse] at h1 h2
  exact ⟨abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩,
    abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩

/-- **Joint shell stability of the linearized Randers X-ray transform (ℝ³).** Let `n` be a `C²`
simple Herglotz index on `B_R ⊂ ℝ³` and `0 < r₀ < R`. There is the radial derivative `n'` of `n`
such that for every `ε > 0` there is `δ₀ > 0` with: for every `C²` symmetric 2-tensor `h` on the
ball and every `C¹` 1-form `A` near the shell, D9's gauge potential `v` of `h` and some `Dv` have
the properties of `curved_herglotz_sym2_shell_gauge_stability_3D`, and if the gauged parts
`h - L_v g₀` and `shellTangential A R` meet their size hypotheses (`G, L, A₂, σ` and
`G₁, L₁, A₁, σ₁`) and `|I₂ h + I₁ A| ≤ min(ρ(r₀)², ρ(r₀)) δ` on every minimizing curve that stays
in the shell, with `0 ≤ δ ≤ δ₀`, then `|h x u w - (L_v g₀) x u w| ≤ ε n⁴ ‖x‖²` for unit `u, w`
AND `‖shellTangential A R x‖ ≤ ε n² ‖x‖`, for `r₀ ≤ ‖x‖ ≤ R`. -/
theorem curved_herglotz_randers_joint_shell_stability_3D {n : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R)
    (hH : IsC2SimpleHerglotzRadial n R) (hr₀ : r₀ ∈ Ioo 0 R) (G L A₂ σ G₁ L₁ A₁ σ₁ : ℝ)
    (hσ : 1 < σ) (hS : 0 < L + G) (hσ₁ : 1 < σ₁) (hS₁ : 0 < L₁ + G₁) :
    ∃ n' : ℝ → ℝ, (∀ r ∈ Ioo 0 R, HasDerivAt n (n' r) r) ∧
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (h : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      IsC2Sym2TensorOnBall h Dh D2h R → ContDiffOn ℝ 1 A (shellNbhd r₀ R) →
      ∃ Dv : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        ContinuousOn (radialGaugePotential n h Dh R) (Metric.closedBall 0 R \ {0}) ∧
        ContinuousOn Dv (Metric.closedBall 0 R \ {0}) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
          HasFDerivAt (radialGaugePotential n h Dh R) (Dv x) x) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          radialGaugePotential n h Dh R x = 0) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
          ∀ w, conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x x w = h x x w) ∧
        ((∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
            |planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ x| ≤
              G) →
        (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ x -
              planeComp2 n r₀ (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) e₁ e₂ y| ≤
              L * ‖x - y‖) →
        HasSym2JacksonBound n (gaugeRem n n' h (radialGaugePotential n h Dh R) Dv) A₂ σ r₀ R →
        (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
            |planeComp n r₀ (shellTangential A R) e₁ e₂ x| ≤ G₁) →
        (∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
          ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
            |planeComp n r₀ (shellTangential A R) e₁ e₂ x -
              planeComp n r₀ (shellTangential A R) e₁ e₂ y| ≤ L₁ * ‖x - y‖) →
        HasOneFormJacksonBound n (shellTangential A R) A₁ σ₁ r₀ R →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ c : AdmissibleRadialCurve R x y, radialLen n c.γ c.γ' = radialBdryDist n R x y →
            (∀ t ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ t‖) →
            |randersLinearizedXRay n h A c.γ c.γ'| ≤ min (rho n r₀ ^ 2) (rho n r₀) * δ) →
        0 ≤ δ → δ ≤ δ₀ →
          (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
            ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
              |h x u w - conformalLieDeriv n n' (radialGaugePotential n h Dh R) Dv x u w| ≤
                ε * (n ‖x‖ ^ 4 * ‖x‖ ^ 2)) ∧
          ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
            ‖shellTangential A R x‖ ≤ ε * (n ‖x‖ ^ 2 * ‖x‖)) := by
  obtain ⟨n', hn', h2⟩ := curved_herglotz_sym2_shell_gauge_stability_3D hR hH hr₀ G L A₂ σ hσ hS
  refine ⟨n', hn', fun ε hε => ?_⟩
  obtain ⟨δ₂, hδ₂, m2⟩ := h2 ε hε
  obtain ⟨δ₁, hδ₁, m1⟩ := curved_herglotz_oneForm_shell_gauge_stability
    (V := EuclideanSpace ℝ (Fin 3)) hR hH hr₀ G₁ L₁ A₁ σ₁ hσ₁ hS₁ ε hε
  refine ⟨min δ₂ δ₁, lt_min hδ₂ hδ₁, fun h Dh D2h A δ hC2 hA => ?_⟩
  obtain ⟨Dv, a1, a2, a3, a4, a5, imp⟩ := m2 h Dh D2h δ hC2
  refine ⟨Dv, a1, a2, a3, a4, a5, fun hG hL hJ hG₁ hL₁ hJ₁ hdata hδ hδδ₀ => ⟨?_, ?_⟩⟩
  · exact imp hG hL hJ (fun x hx y hy c hm hc _ =>
      ((randers_data_split hdata) x hx y hy c hm hc).1.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ)) hδ (hδδ₀.trans (min_le_left _ _))
  · exact m1 A δ hA hG₁ hL₁ hJ₁ (fun x hx y hy c hm hc =>
      ((randers_data_split hdata) x hx y hy c hm hc).2.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ)) hδ (hδδ₀.trans (min_le_right _ _))

/-- **Witness with both parts non-zero.** In the homogeneous ball of `ℝ³` (`n ≡ 1`),
`0 < r₀ < R`, unit `a ⊥ b`: for every `ε' > 0` there are the `δ₀` of
`curved_herglotz_randers_joint_shell_stability_3D` (with `G = L = 1`, `(A₂, σ) = (0, 2)`,
`G₁ = L₁ = A₁ = 1`, `σ₁ = 2`), `ε, t > 0` and `δ ≤ δ₀` such that the pair
`h = tanMetric ε`, `A ≡ t a` has joint data at most `min(ρ(r₀)², ρ(r₀)) δ` and meets every
hypothesis; `h(r₀ b)(a, a) = ε r₀²` and the gauged form has norm `t R / r₀` at `r₀ b`, so neither
part is zero, and both conclusions hold. The 1-form gauge is exercised (`A` is not tangential);
the 2-tensor gauge is trivial (`h` has gauge potential `0`). #1500's non-zero-gauge witness
`tanLie` is not used: its data is controlled only on gauge-invariant curves, while the 1-form half
(D16f) needs data on every in-shell minimizer. -/
theorem randers_joint_shell_example_3D {R r₀ : ℝ} (hR : 0 < R) (hr₀ : r₀ ∈ Ioo 0 R)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ∃ n' : ℝ → ℝ, (∀ r ∈ Ioo 0 R, HasDerivAt (quadIndex 1 0) (n' r) r) ∧
    ∀ ε' > 0, ∃ δ₀ > 0, ∃ ε > 0, ∃ t > 0, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ δ₀ ∧
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ c : AdmissibleRadialCurve R x y,
          radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
          (∀ s ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ s‖) →
          |randersLinearizedXRay (quadIndex 1 0) (tanMetric ε)
              (fun _ : EuclideanSpace ℝ (Fin 3) => t • a) c.γ c.γ'| ≤
            min (rho (quadIndex 1 0) r₀ ^ 2) (rho (quadIndex 1 0) r₀) * δ) ∧
      tanMetric ε (r₀ • b) a a = ε * r₀ ^ 2 ∧
      ‖shellTangential (fun _ : EuclideanSpace ℝ (Fin 3) => t • a) R (r₀ • b)‖ = t * R / r₀ ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ∀ u w : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖w‖ = 1 →
          |tanMetric ε x u w - conformalLieDeriv (quadIndex 1 0) n'
            (radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R) Dv x u w| ≤
            ε' * (quadIndex 1 0 ‖x‖ ^ 4 * ‖x‖ ^ 2)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        ‖shellTangential (fun _ : EuclideanSpace ℝ (Fin 3) => t • a) R x‖ ≤
          ε' * (quadIndex 1 0 ‖x‖ ^ 2 * ‖x‖) := by
  have hr0 := hr₀.1
  obtain ⟨n', hn', hmain⟩ := curved_herglotz_randers_joint_shell_stability_3D hR
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 0) hR one_pos le_rfl) hr₀ 1 1 0 2
    1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n', hn', fun ε' hε' => ?_⟩
  obtain ⟨δ₀, hδ₀, hm⟩ := hmain ε' hε'
  set m := min (r₀ ^ 2) r₀ with hmdef
  have hm0 : 0 < m := lt_min (by positivity) hr0
  set ε := min (min (1 / 4) (r₀ / 16)) (δ₀ * m / (4 * R ^ 3)) with hεdef
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r₀ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ δ₀ * m / (4 * R ^ 3) := min_le_right _ _
  set t := min (min (r₀ ^ 2 / (8 * R)) (r₀ ^ 3 / (8 * R))) (δ₀ * m / (4 * R)) with htdef
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht1 : t ≤ r₀ ^ 2 / (8 * R) := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ r₀ ^ 3 / (8 * R) := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ δ₀ * m / (4 * R) := min_le_right _ _
  set δ := (2 * ε * R ^ 3 + 2 * t * R) / m with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hδδ₀ : δ ≤ δ₀ := by
    rw [hδdef, div_le_iff₀ hm0]
    rw [le_div_iff₀ (by positivity)] at hε3 ht3
    linarith
  have hrho1 : rho (quadIndex 1 0) r₀ = r₀ := by simp [rho, quadIndex]
  have hrho : min (rho (quadIndex 1 0) r₀ ^ 2) (rho (quadIndex 1 0) r₀) * δ =
      2 * ε * R ^ 3 + 2 * t * R := by
    rw [hrho1, ← hmdef, hδdef]; field_simp
  set A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ => t • a
  obtain ⟨Dv, -, hDv_c, hv_d, -, -, himp⟩ := hm (tanMetric ε) (tanDh ε) (tanD2h ε) A δ
    (tanMetric_isC2 ε R) contDiffOn_const
  -- the 2-tensor part (as in `tanMetric_shell_gauge_example_3D`)
  have hv0 := radialGaugePotential_tanMetric (quadIndex 1 0) ε R
  set v := radialGaugePotential (quadIndex 1 0) (tanMetric ε) (tanDh ε) R
  have hDv0 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, Dv x = 0 := by
    have hopen : EqOn Dv (fun _ => 0) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}) := by
      intro x hx
      have h1 := hv_d x hx
      rw [hv0] at h1
      exact h1.unique (hasFDerivAt_const 0 x)
    exact hopen.of_subset_closure hDv_c continuousOn_const
      (fun y hy => ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩) closedBall_diff_zero_subset_closure
  have hrem : ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv x = tanMetric ε x := by
    intro x hx1 hx2
    have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0} :=
      ⟨by simpa using hx2, fun h0 => by rw [h0, norm_zero] at hx1; linarith⟩
    ext u w
    rw [gaugeRem_apply]
    simp [conformalLieDeriv, hv0, hDv0 x hx]
  have hpc : ∀ e₁ e₂ (x : EuclideanSpace ℝ (Fin 3)), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
      planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv) e₁ e₂ x =
        planeComp2 (quadIndex 1 0) r₀ (tanMetric ε) e₁ e₂ x := fun e₁ e₂ x hx1 hx2 => by
    simp only [planeComp2, hrem x hx1 hx2]
  have hG : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
          e₁ e₂ x| ≤ 1 := fun e₁ e₂ he₁ he₂ _ x hx1 hx2 => by
    rw [hpc e₁ e₂ x hx1 hx2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).1 x hx1 hx2
    linarith
  have hL : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
            e₁ e₂ x -
          planeComp2 (quadIndex 1 0) r₀ (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv)
            e₁ e₂ y| ≤ 1 * ‖x - y‖ := fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 => by
    rw [hpc e₁ e₂ x hx1 hx2, hpc e₁ e₂ y hy1 hy2]
    have := (planeComp2_tanMetric_bound_lip (R := R) hε.le he₁ he₂ hr0).2 x y hx1 hx2 hy1 hy2
    have h16 : 16 * ε / r₀ ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    exact this.trans (mul_le_mul_of_nonneg_right h16 (norm_nonneg _))
  have hJ : HasSym2JacksonBound (quadIndex 1 0)
      (gaugeRem (quadIndex 1 0) n' (tanMetric ε) v Dv) 0 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨a', b', hab'⟩ := tanMetric_hasSym2JacksonBound (ε := ε) (R := R) (σ := 2) hr0
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    refine ⟨a', b', fun φ => ?_⟩
    have hn : ‖r • (Real.cos φ • e₁ + Real.sin φ • e₂)‖ = r := by
      rw [norm_smul, norm_cos_smul_add_sin_smul he₁ he₂ he₁₂, mul_one,
        Real.norm_of_nonneg (hr0.le.trans hr.1)]
    rw [hpc e₁ e₂ _ (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)]; exact hab' φ
  -- the 1-form part (as in `constForm_shell_gauge_example`)
  have hGc : 2 * |t| * R / r₀ ^ 2 ≤ 1 := by
    rw [abs_of_pos ht, div_le_one (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht1; nlinarith [mul_pos ht hR]
  have hLc : 8 * |t| * R / r₀ ^ 3 ≤ 1 := by
    rw [abs_of_pos ht, div_le_one (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ht2; nlinarith [mul_pos ht hR]
  have hG₁ : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential A R) e₁ e₂ x| ≤ 1 :=
    fun e₁ e₂ he₁ he₂ _ x hx1 hx2 =>
      ((planeComp_constGauged_bound_lip (t := t) ha he₁ he₂ hr0 hR.le).1 x hx1 hx2).trans hGc
  have hL₁ : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      ∀ x y : EuclideanSpace ℝ (Fin 3), r₀ ≤ ‖x‖ → ‖x‖ ≤ R → r₀ ≤ ‖y‖ → ‖y‖ ≤ R →
        |planeComp (quadIndex 1 0) r₀ (shellTangential A R) e₁ e₂ x -
          planeComp (quadIndex 1 0) r₀ (shellTangential A R) e₁ e₂ y| ≤ 1 * ‖x - y‖ :=
    fun e₁ e₂ he₁ he₂ _ x y hx1 hx2 hy1 hy2 =>
      ((planeComp_constGauged_bound_lip (t := t) ha he₁ he₂ hr0 hR.le).2 x y hx1 hx2 hy1
        hy2).trans (mul_le_mul_of_nonneg_right hLc (norm_nonneg _))
  have hJ₁ : HasOneFormJacksonBound (quadIndex 1 0) (shellTangential A R) 1 2 r₀ R := by
    intro e₁ e₂ he₁ he₂ he₁₂ r hr K
    obtain ⟨u, w, huw⟩ := constGauged_hasOneFormJacksonBound (t := t) (σ := 2) ha hr0 hR.le
      e₁ e₂ he₁ he₂ he₁₂ r hr K
    exact ⟨u, w, fun φ => (huw φ).trans
      (mul_le_mul_of_nonneg_right hGc (by positivity))⟩
  -- the joint data
  have hdata : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 0) c.γ c.γ' = radialBdryDist (quadIndex 1 0) R x y →
        (∀ s ∈ Icc (0 : ℝ) 1, r₀ ≤ ‖c.γ s‖) →
        |randersLinearizedXRay (quadIndex 1 0) (tanMetric ε) A c.γ c.γ'| ≤
          min (rho (quadIndex 1 0) r₀ ^ 2) (rho (quadIndex 1 0) r₀) * δ := by
    intro x hx y hy c hmin _
    rw [hrho, randersLinearizedXRay]
    have h2 := tanMetric_data_le hε.le hx hy c hmin
    have h1 := constForm_oneForm_data_le (t := t) ha hx hy c hmin
    rw [abs_of_pos ht] at h1
    exact (abs_add_le _ _).trans (add_le_add h2 h1)
  have hval : tanMetric ε (r₀ • b) a a = ε * r₀ ^ 2 := by
    simp only [tanMetric_apply, real_inner_self_eq_norm_sq, ha, norm_smul, hb,
      real_inner_smul_left, Real.norm_of_nonneg hr0.le]
    rw [real_inner_comm a b, hab]; ring
  have hrb : ‖r₀ • b‖ = r₀ := by rw [norm_smul, hb, mul_one, Real.norm_of_nonneg hr0.le]
  have hnorm : ‖shellTangential A R (r₀ • b)‖ = t * R / r₀ := by
    have hb0 : r₀ • b ≠ 0 := norm_pos_iff.1 (by rw [hrb]; exact hr0)
    rw [shellTangential_const hb0, hrb]
    have : inner ℝ (r₀ • b) a = 0 := by rw [real_inner_smul_left, real_inner_comm, hab, mul_zero]
    rw [this, zero_div, zero_smul, sub_zero, norm_smul, ha, mul_one,
      Real.norm_of_nonneg (by positivity)]
  obtain ⟨c1, c2⟩ := himp hG hL hJ hG₁ hL₁ hJ₁ hdata hδ hδδ₀
  exact ⟨δ₀, hδ₀, ε, hε, t, ht, δ, hδ, hδδ₀, Dv, hdata, hval, hnorm, c1, c2⟩

end MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D
