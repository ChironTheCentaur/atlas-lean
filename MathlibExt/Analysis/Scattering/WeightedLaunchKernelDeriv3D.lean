/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D

/-!
# The derivative of a weighted launch kernel (nonlinear rigidity W3d)

Review R2 of #1747: W5 needs the remainder `K_{(w - c)A}` small in `C¹` in `y`, not only in size
(`abs_launchKernel_phaseWeight_sub_le`). A launch kernel is
`K_B(y) = launchDens(y) · (B(q₊(y)) + B(q₋(y)))` with the two sheet launch coordinates
`q₊ = sheetPos`, `q₋ = sheetNeg` (`launchKernel_mul_eq`). The chain rule through the launch chart
gives, for `B = (w - c) · A` with `|w - c| ≤ ε` and `‖∂_q w‖ ≤ ε₁` at the two sheet points,

  `‖∂_y K_{(w - c)A}(y)‖ ≤ ε · 𝒟_A(y) + ε₁ · 𝒞_A(y)`,

where `𝒟_A = |dens| (‖∂A(q₊)‖ ‖∂q₊‖ + ‖∂A(q₋)‖ ‖∂q₋‖) + (|A(q₊)| + |A(q₋)|) ‖∂ dens‖` is exactly the
chain-rule majorant of `‖∂_y K_A‖` (`norm_fderiv_launchKernel_le`) and
`𝒞_A = |dens| (|A(q₊)| ‖∂q₊‖ + |A(q₋)| ‖∂q₋‖)` is the kernel of `|A|` with the launch-chart
factor `‖∂q±‖`. This is the reviewer's `ε₁ · K_{|A| + |∂A|}`, with the chart factors written out.

## Main results

* `hasFDerivAt_twoSheet`: the exact chain rule for `y ↦ dens(y) (B(q₊ y) + B(q₋ y))`.
* `norm_fderiv_launchKernel_le`: the majorant `𝒟_B` of `‖∂_y K_B‖`.
* `norm_fderiv_launchKernel_weight_sub_le` (headline, W3d).
* `phaseWeight_fderiv_le`: the instance `w = phaseWeight a Zc z` (W2's weight read on the launch
  of the own point `z`), where `∂_q w` is the `q`-derivative at FIXED `z`: W5b-3's edge words in
  box units (`launch_weight_bounds`, #1759) supply `ε₁`; they are hypotheses here.

## Scope

Pointwise in `y`, at a point where the launch chart and the amplitudes are differentiable. It is
a physical-space bound and does not use any column weight (RULINGS 32, 37, 38 do not touch it).
Bounding `𝒟_A` and `𝒞_A` themselves (decay, `|Δ|`-orders) is the job of the unweighted kernel
bounds (K2B-4/5); W3d only moves `w - c` out as `ε`, `ε₁`. Not used: #1746 (its factor bounds are
for the rate part, W3b).

Credit: method of Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). No novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D

open Real Set
open MathlibExt.Analysis.Scattering.KernelToBox3D (E3)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
open MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D

/-- The launch-parameter space `(θ, λ, s)`. -/
abbrev Pq : Type := ℝ × ℝ × ℝ

/-! ## The chain rule for a two-sheet kernel -/

/-- **Chain rule.** `∂_y [dens(y) (B(q₊ y) + B(q₋ y))] =
dens(y) (∂B(q₊) ∘ ∂q₊ + ∂B(q₋) ∘ ∂q₋) + (B(q₊) + B(q₋)) ∂dens`. -/
theorem hasFDerivAt_twoSheet {dens : E3 → ℝ} {qp qm : E3 → Pq} {B : Pq → ℝ} {y : E3}
    {D : E3 →L[ℝ] ℝ} {Qp Qm : E3 →L[ℝ] Pq} {Bp Bm : Pq →L[ℝ] ℝ}
    (hd : HasFDerivAt dens D y) (hqp : HasFDerivAt qp Qp y) (hqm : HasFDerivAt qm Qm y)
    (hBp : HasFDerivAt B Bp (qp y)) (hBm : HasFDerivAt B Bm (qm y)) :
    HasFDerivAt (fun y => dens y * (B (qp y) + B (qm y)))
      (dens y • (Bp.comp Qp + Bm.comp Qm) + (B (qp y) + B (qm y)) • D) y := by
  have hs : HasFDerivAt (fun y => B (qp y) + B (qm y)) (Bp.comp Qp + Bm.comp Qm) y :=
    (hBp.comp y hqp).add (hBm.comp y hqm)
  exact hd.mul hs

/-- **The majorant of the derivative of a two-sheet kernel.** -/
theorem norm_twoSheet_deriv_le (dens0 Bp0 Bm0 : ℝ) (D : E3 →L[ℝ] ℝ) (Qp Qm : E3 →L[ℝ] Pq)
    (Bp Bm : Pq →L[ℝ] ℝ) :
    ‖dens0 • (Bp.comp Qp + Bm.comp Qm) + (Bp0 + Bm0) • D‖ ≤
      |dens0| * (‖Bp‖ * ‖Qp‖ + ‖Bm‖ * ‖Qm‖) + (|Bp0| + |Bm0|) * ‖D‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · exact ContinuousLinearMap.opNorm_comp_le _ _
    · exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)

/-- **`∂_y K_B` for a launch kernel** (chain rule through the launch chart), with its majorant
`𝒟_B`. Hypotheses: the launch density and the two sheet maps are differentiable at `y`, and the
amplitude at the two sheet points. -/
theorem norm_fderiv_launchKernel_le {d : Fin 3 → ℝ} {e ψz : E3 → E3} {B : Pq → ℝ} {y : E3}
    {D : E3 →L[ℝ] ℝ} {Qp Qm : E3 →L[ℝ] Pq} {Bp Bm : Pq →L[ℝ] ℝ}
    (hd : HasFDerivAt (launchDens d e ψz) D y) (hqp : HasFDerivAt (sheetPos d ψz) Qp y)
    (hqm : HasFDerivAt (sheetNeg d ψz) Qm y)
    (hBp : HasFDerivAt B Bp (sheetPos d ψz y)) (hBm : HasFDerivAt B Bm (sheetNeg d ψz y)) :
    HasFDerivAt (launchKernel d e ψz B)
        (launchDens d e ψz y • (Bp.comp Qp + Bm.comp Qm) +
          (B (sheetPos d ψz y) + B (sheetNeg d ψz y)) • D) y ∧
      ‖fderiv ℝ (launchKernel d e ψz B) y‖ ≤
        |launchDens d e ψz y| * (‖Bp‖ * ‖Qp‖ + ‖Bm‖ * ‖Qm‖) +
          (|B (sheetPos d ψz y)| + |B (sheetNeg d ψz y)|) * ‖D‖ := by
  have hK : launchKernel d e ψz B =
      fun y => launchDens d e ψz y * (B (sheetPos d ψz y) + B (sheetNeg d ψz y)) := rfl
  have h := hasFDerivAt_twoSheet hd hqp hqm hBp hBm
  rw [← hK] at h
  exact ⟨h, h.fderiv ▸ norm_twoSheet_deriv_le _ _ _ D Qp Qm Bp Bm⟩

/-! ## W3d: the weighted remainder -/

/-- The derivative of one sheet's amplitude `(w - c) · A`, bounded by `ε ‖∂A‖ + ε₁ |A|`. -/
theorem norm_weight_sub_deriv_le {w A : Pq → ℝ} {c ε ε₁ : ℝ} {q : Pq} {W' A' : Pq →L[ℝ] ℝ}
    (hw : |w q - c| ≤ ε) (hw' : ‖W'‖ ≤ ε₁) :
    ‖(w q - c) • A' + A q • W'‖ ≤ ε * ‖A'‖ + ε₁ * |A q| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)

/-- **W3d (headline): the `y`-derivative of the weighted remainder kernel.** If, at the two sheet
points `q± = q±(y)`, the weight satisfies `|w(q±) - c| ≤ ε` and `‖∂_q w(q±)‖ ≤ ε₁`, then
`‖∂_y K_{(w - c)A}(y)‖ ≤ ε · 𝒟_A(y) + ε₁ · 𝒞_A(y)` with
`𝒟_A = |dens| (‖∂A(q₊)‖ ‖∂q₊‖ + ‖∂A(q₋)‖ ‖∂q₋‖) + (|A(q₊)| + |A(q₋)|) ‖∂ dens‖` (the majorant of
`‖∂_y K_A‖`, `norm_fderiv_launchKernel_le`) and `𝒞_A = |dens| (|A(q₊)| ‖∂q₊‖ + |A(q₋)| ‖∂q₋‖)`. -/
theorem norm_fderiv_launchKernel_weight_sub_le {d : Fin 3 → ℝ} {e ψz : E3 → E3}
    {w A : Pq → ℝ} {c ε ε₁ : ℝ} {y : E3}
    {D : E3 →L[ℝ] ℝ} {Qp Qm : E3 →L[ℝ] Pq} {Wp Wm Ap Am : Pq →L[ℝ] ℝ}
    (hd : HasFDerivAt (launchDens d e ψz) D y) (hqp : HasFDerivAt (sheetPos d ψz) Qp y)
    (hqm : HasFDerivAt (sheetNeg d ψz) Qm y)
    (hWp : HasFDerivAt w Wp (sheetPos d ψz y)) (hWm : HasFDerivAt w Wm (sheetNeg d ψz y))
    (hAp : HasFDerivAt A Ap (sheetPos d ψz y)) (hAm : HasFDerivAt A Am (sheetNeg d ψz y))
    (hwp : |w (sheetPos d ψz y) - c| ≤ ε) (hwm : |w (sheetNeg d ψz y) - c| ≤ ε)
    (hwp' : ‖Wp‖ ≤ ε₁) (hwm' : ‖Wm‖ ≤ ε₁) :
    ‖fderiv ℝ (launchKernel d e ψz (fun q => (w q - c) * A q)) y‖ ≤
      ε * (|launchDens d e ψz y| * (‖Ap‖ * ‖Qp‖ + ‖Am‖ * ‖Qm‖) +
          (|A (sheetPos d ψz y)| + |A (sheetNeg d ψz y)|) * ‖D‖) +
        ε₁ * (|launchDens d e ψz y| *
          (|A (sheetPos d ψz y)| * ‖Qp‖ + |A (sheetNeg d ψz y)| * ‖Qm‖)) := by
  set qp := sheetPos d ψz y
  set qm := sheetNeg d ψz y
  have hε : 0 ≤ ε := (abs_nonneg _).trans hwp
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans hwp'
  have hBp : HasFDerivAt (fun q => (w q - c) * A q) ((w qp - c) • Ap + A qp • Wp) qp :=
    (hWp.sub_const c).mul hAp
  have hBm : HasFDerivAt (fun q => (w q - c) * A q) ((w qm - c) • Am + A qm • Wm) qm :=
    (hWm.sub_const c).mul hAm
  have hmain := (norm_fderiv_launchKernel_le hd hqp hqm hBp hBm).2
  refine hmain.trans ?_
  have h1 := norm_weight_sub_deriv_le (A := A) (A' := Ap) hwp hwp'
  have h2 := norm_weight_sub_deriv_le (A := A) (A' := Am) hwm hwm'
  have h3 : |(w qp - c) * A qp| ≤ ε * |A qp| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hwp (abs_nonneg _)
  have h4 : |(w qm - c) * A qm| ≤ ε * |A qm| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hwm (abs_nonneg _)
  set ρ := |launchDens d e ψz y|
  have hρ : 0 ≤ ρ := abs_nonneg _
  calc ρ * (‖(w qp - c) • Ap + A qp • Wp‖ * ‖Qp‖ + ‖(w qm - c) • Am + A qm • Wm‖ * ‖Qm‖) +
        (|(w qp - c) * A qp| + |(w qm - c) * A qm|) * ‖D‖
      ≤ ρ * ((ε * ‖Ap‖ + ε₁ * |A qp|) * ‖Qp‖ + (ε * ‖Am‖ + ε₁ * |A qm|) * ‖Qm‖) +
          (ε * |A qp| + ε * |A qm|) * ‖D‖ := by
        gcongr
    _ = _ := by ring

/-- **The instance `w = phaseWeight a Zc z`** (W2's weight read on the launch from the own point
`z`): at fixed `z` its `q`-derivative is that of `a ∘ Zc z`, so `‖∂_q w‖ ≤ ε₁` is the chain rule
bound `‖∂a‖ ‖∂_q Zc‖ ≤ ε₁` (W5b-3's edge words, `launch_weight_bounds` on #1759, supply it). -/
theorem phaseWeight_fderiv_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P → ℝ} {Zc : E3 → Pq → P} {z : E3} {q : Pq} {a' : P →L[ℝ] ℝ} {Z' : Pq →L[ℝ] P}
    {ε₁ : ℝ} (ha : HasFDerivAt a a' (Zc z q)) (hZ : HasFDerivAt (Zc z) Z' q)
    (hb : ‖a'‖ * ‖Z'‖ ≤ ε₁) :
    HasFDerivAt (phaseWeight a Zc z) (a'.comp Z') q ∧ ‖a'.comp Z'‖ ≤ ε₁ :=
  ⟨ha.comp q hZ, (ContinuousLinearMap.opNorm_comp_le _ _).trans hb⟩

end MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D

end
