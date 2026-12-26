/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaZ3D

/-!
# The `conj(Δa)` term on a good frame (rung A2-4d)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

`enorm_lapS_good_le`: on a frame where `Z ≤ L` (piece (c)), `Σₗ N_σ(∂ₗ gs) ≤ L²` (piece (e)), the
two
plane masses of `χ e^{-iΦ}` are `≤ L` (piece (d), `DAvgStmt`) and the twist costs `2πr` (piece (d),
`DJKerStmt`), the `conj(Δa)` term of `srcA` against `θw` is `≤ K (1+ρ)(1+L) X(w)^{1/2}` with `K`
uniform in the potential (`Σ‖Aⱼ‖_{s,3} ≤ D₀`), the frame, `N ≥ 1`, `τ ≥ 1` and `0 ≤ r ≤ ρ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **The `conj(Δa)` term on a good frame**: when `Z ≤ L`, `Σₗ N_σ(∂ₗ gs) ≤ L²`, the two plane
masses
of `χ e^{-iΦ}` are `≤ L` and the twist costs `2πr` (piece (d)), the term is
`≤ K (1+ρ)(1+L) X(w)^{1/2}`, `K` uniform. -/
theorem enorm_lapS_good_le {s σ σ' Lψ : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hσ0 : 0 < σ)
    (hσσ' : σ < σ') (hσ1 : σ < 1) (hLψ : 0 ≤ Lψ) (θ : 𝓢(E3, ℂ)) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    {χ ψ : 𝓢(E3, ℂ)}
    (hχc : HasCompactSupport (χ : E3 → ℂ)) (hψc : HasCompactSupport (ψ : E3 → ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ Lψ * ‖x - y‖)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) {Rχ : ℝ} (hRχ : 1 ≤ Rχ)
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (τ : ℝ), 1 ≤ τ → ∀ {ρ r L : ℝ}, 0 ≤ r → r ≤ ρ → 0 ≤ L →
      habZ ψ N U P Rχ ≤ L →
      ∑ l, habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) ≤
        ENNReal.ofReal (L ^ 2) →
      (∀ l, wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
        wMassF (habV U) σ' (fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) ≤
          ENNReal.ofReal L) →
      (∀ l, wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => jKer r U x *
          (χ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ≤
        wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) +
          ENNReal.ofReal (2 * Real.pi * r) * wMassF (habV U) σ' (fun x => χ x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) →
      ∀ w : 𝓢(E3, ℂ),
        ‖∫ x, conj (lapS (habAmp χ ψ N U P r) x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
          K * ENNReal.ofReal ((1 + ρ) * (1 + L)) *
            habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) := by
  obtain ⟨C, Cs, Cm, hC, hCs, hCm, Cθ, Ce, hCθ, hCe, H⟩ :=
    UnboundedMagneticA24Lap3D.enorm_integral_lapS_amp_le hs hs1 hσ0 hσσ' hσ1 hLψ θ
  obtain ⟨Cc, hCc, Hc⟩ := lpchia_c_terms_le hs hs1 D₀ hχc hRχ hχs hψ1 hψs
  set Bχ : ℝ := SchwartzMap.seminorm ℝ 0 0 χ with hBχ
  set Bd : ℝ := 6 * SchwartzMap.seminorm ℝ 0 1 χ with hBd
  set e : ℝ := Real.exp (Ce * D₀) with he
  set α : ℝ≥0∞ := ENNReal.ofReal (Bχ * e) ^ 2 + 2 * ENNReal.ofReal e ^ (2 : ℝ) *
    (ENNReal.ofReal Bd ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * Rχ)) +
      ENNReal.ofReal Bχ ^ (2 : ℝ) * (Cs * ENNReal.ofReal D₀ ^ (2 : ℝ))) with hα
  set K₀ : ℝ≥0∞ := 84 * ENNReal.ofReal (Cc ^ 2) + 192 * ENNReal.ofReal (Cc ^ 2) +
    48 * (3 * (C * α + (C * (Cm * ENNReal.ofReal D₀) * 7) ^ 2)) with hK₀
  have hα_top : α ≠ ⊤ := by
    have : volume (closedBall (0 : ℂ) (2 * Rχ)) ≠ ⊤ := measure_closedBall_lt_top.ne
    simp only [hα]
    refine ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top) this, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by norm_num) ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top hCs
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))⟩)⟩
  have hK₀ : K₀ ≠ ⊤ := by
    simp only [hK₀]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top hC hα_top, ENNReal.pow_ne_top (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hCm ENNReal.ofReal_ne_top)) (by simp))⟩))⟩
  refine ⟨K₀ ^ (1 / 2 : ℝ) * ENNReal.ofReal Cθ ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK₀)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), ?_⟩
  intro P hi hm hS U N hN τ hτ ρ r L hr hrρ hL hZ hNs hW hJ w
  have hS' : ∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ j)).trans hS)
  have hSr : ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ := by
    rw [← ENNReal.toReal_sum fun j _ => hS' j]
    exact ENNReal.toReal_le_of_le_ofReal hD₀ hS
  have hψ0 : ∀ x : E3, 1 < ‖x‖ → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hχR : ∀ x : E3, Rχ < ‖x‖ → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hχs h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hχB : ∀ x, ‖χ x‖ ≤ Bχ := fun x => by
    have := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ 0 x
    simpa [norm_iteratedFDeriv_zero] using this
  have hdB : ∀ x, ‖dbarEc (rotHabFrame U) (⇑χ) x‖ ≤ Bd := fun x => by
    have h := norm_iteratedFDeriv_dbarEc_le (rotHabFrame U) (χ.smooth ⊤) 0 x
    have h2 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ 1 x
    rw [norm_iteratedFDeriv_zero] at h
    simp only [hBd]; linarith
  have HU := H χ ψ hχc hψc hψ1 hψL hψ0 hχR hχB U hdB N hN P hi hm hS' τ hτ r w
  obtain ⟨hI1, hI2⟩ := Hc P hi hm hS' hSr U N hN ρ r (by rw [abs_of_nonneg hr]; exact hrρ)
  have hρ0 : 0 ≤ ρ := hr.trans hrρ
  set Q : ℝ := (1 + ρ) * (1 + L) with hQ
  have hQ1 : 1 ≤ Q := by nlinarith
  set E : ℝ≥0∞ := ENNReal.ofReal Q
  have hZ0 : 0 ≤ habZ ψ N U P Rχ := ENNReal.toReal_nonneg
  have hcQ : ENNReal.ofReal ((Cc * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ^ 2) ≤
      ENNReal.ofReal (Cc ^ 2) * E ^ 2 := by
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Cc * (1 + ρ) * (1 + habZ ψ N U P Rχ) ≤ Cc * Q := by
      rw [hQ, ← mul_assoc]; gcongr
    calc _ ≤ (Cc * Q) ^ 2 := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (Ce * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) ≤ e :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hSr hCe)
  have hNsl : ∀ l, habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) ≤
      E ^ 2 := fun l => by
    refine (Finset.single_le_sum (f := fun l => habNs (habV U) σ
      (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P))) (fun i _ => zero_le)
      (Finset.mem_univ l)).trans (hNs.trans ?_)
    rw [← ENNReal.ofReal_pow (by linarith)]
    have hLQ : L ≤ Q := by nlinarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL hLQ 2)
  have hWl : ∀ l, wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
      (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ≤
      7 * E := fun l => by
    have e1 : (fun x => χ x * (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
        (gsOne ψ N U P) x))) = fun x => jKer r U x * (χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)) := funext fun x => by ring
    rw [e1]
    refine (hJ l).trans ?_
    have hA := (le_self_add).trans (hW l)
    have hB := (le_add_self).trans (hW l)
    calc _ ≤ ENNReal.ofReal L + ENNReal.ofReal (2 * Real.pi * r) * ENNReal.ofReal L := by
          gcongr
      _ = ENNReal.ofReal (L + 2 * Real.pi * r * L) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hL (by positivity)]
      _ ≤ ENNReal.ofReal (7 * Q) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hπ := Real.pi_lt_d2
          have : 2 * Real.pi * r * L ≤ 7 * ρ * L := by
            have : 2 * Real.pi * r ≤ 7 * ρ := by nlinarith [Real.pi_pos]
            exact mul_le_mul_of_nonneg_right this hL
          nlinarith
      _ = 7 * E := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; rfl
  have hBχ0 : 0 ≤ Bχ := apply_nonneg _ _
  have hbig : 84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * (jKer r U x *
              Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ξ‖ₑ ^ 2) +
            192 * (∑ l, ∫⁻ ξ, ‖𝓕 (BoundedMagneticCalderonStatement3D.pd l fun y =>
              dbarEc (rotHabFrame U) (⇑χ) y * (jKer r U y *
                Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y))) ξ‖ₑ ^ 2) +
            48 * ∑ l, (C * (ENNReal.ofReal (Bχ * Real.exp (Ce * ∑ j,
                (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ 2 +
                2 * ENNReal.ofReal (Real.exp (Ce * ∑ j,
                  (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ (2 : ℝ) *
                  (ENNReal.ofReal Bd ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * Rχ)) +
                    ENNReal.ofReal Bχ ^ (2 : ℝ) *
                      (Cs * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ)))) *
                habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) +
              (C * (Cm * ∑ j, slobNorm s (fun y => (P.A j y : ℂ))) *
                wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
                  (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
                    (gsOne ψ N U P) x)))) ^ 2) ≤ K₀ * E ^ 2 := by
    calc _ ≤ 84 * (ENNReal.ofReal (Cc ^ 2) * E ^ 2) + 192 * (ENNReal.ofReal (Cc ^ 2) * E ^ 2) +
          48 * ∑ _l : Fin 3, (C * α * E ^ 2 + (C * (Cm * ENNReal.ofReal D₀) * (7 * E)) ^ 2) := by
          gcongr with l
          · exact hI1.trans hcQ
          · exact hI2.trans hcQ
          · simp only [hα]
            gcongr
          · exact hNsl l
          · exact hWl l
      _ = K₀ * E ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  refine HU.trans ?_
  have hE2 : (E ^ 2) ^ (1 / 2 : ℝ) = E := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hfin : (K₀ * E ^ 2) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) ≤
      K₀ ^ (1 / 2 : ℝ) * ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) * ENNReal.ofReal ((1 + ρ) * (1 + L)) *
        habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hE2]
    exact le_of_eq (by ring)
  refine le_trans ?_ hfin
  gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D
