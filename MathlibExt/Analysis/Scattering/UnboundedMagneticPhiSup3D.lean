/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighTail3D

/-!
# A2-4 (v): the sup bound on `∇Φ`, `∇²Φ` (`HabPhiSup` at exponent loss `0`)

For `1/3 < s < 1`, a smooth `ψ` supported in `closedBall 0 ρ` and `D₀ ≥ 0` there is one `K` with

`‖∇Φ(x)‖ ≤ K N` and `‖∇²Φ(x)‖ ≤ K N²`, where
`Φ = habPhase ψ N U P = cauchyPhase (U(e₁+ie₂)) (ψ ∑ⱼ ζⱼ Re P_{≤N}Aⱼ)`,

for every frame `U`, every `N ≥ 1`, every `x`, and every potential with `∑ⱼ ‖Aⱼ‖_{s,3} ≤ D₀`
(`habPhiSup_zero`, i.e. `HabPhiSup ψ P 0 K`, with `K` chosen before `P`).

Route: the A2 phase is MS3d-P3's `habPhase κ ψ N (rotU U) A` with `κ = 𝓕⁻ lpBump`
(`habPhase_eq_frame`: `rotFrameZ U = frameZ (rotU U)`, `lpLow N = convK (dil N κ)` by
`lpLow_eq_conv`, and `Re P_{≤N}A = P_{≤N}A` for real `A` by `conj_lpLow`); MS3d-P3's
`habPhase_bernstein` bounds `N⁻¹ ∂ᵢΦ` and `N⁻² ∂ₖ∂ᵢΦ` by `C (∑ⱼ Qf s Aⱼ)^{1/3}`, and
`Qf s f ≤ 2 ‖f‖_{s,3}³` (`add_le_two_slobNorm`). The operator norms of `∇Φ`, `∇²Φ` are at most
the sums over the coordinate directions (`opNorm_le_sum_basis'`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform ContDiff SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The A2 phase is the MS3d-P3 phase -/

/-- The low-pass kernel `𝓕⁻ lpBump`, as a Schwartz function. -/
def lpKerS : 𝓢(R3, ℂ) := 𝓕⁻ lpBump

theorem lpLow_eq_convK {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    lpLow N A = convK (dil N lpKerS) A := by
  funext x
  rw [lpLow_eq_conv hN hA]
  unfold convK
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [lpKer, kerDil, dil, lpKerS, SchwartzMap.fourierInv_coe, Complex.real_smul]

theorem ofReal_re_lpLow (N : ℝ) (A : R3 → ℝ) (x : R3) :
    (((lpLow N (fun y => (A y : ℂ)) x).re : ℝ) : ℂ) = lpLow N (fun y => (A y : ℂ)) x :=
  Complex.conj_eq_iff_re.1
    (UnboundedMagneticSrcSplit3D.conj_lpLow N (fun _ => Complex.conj_ofReal _) x)

theorem rotFrameZ_eq_frameZ (U : Rot) : rotFrameZ U = frameZ (rotU U) := by
  funext j
  apply Complex.ext <;> simp [rotFrameZ, frameZ, frameZ', bv]

/-- The complex potential `j ↦ (Aⱼ : ℂ)`. -/
def potC (P : MagPot) : Fin 3 → R3 → ℂ := fun j y => (P.A j y : ℂ)

theorem gsOne_eq_habSrc {N : ℝ} (hN : 0 < N) (ψ : R3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) :
    gsOne ψ N U P = habSrc lpKerS ψ N (rotU U) (potC P) := by
  funext x
  rw [gsOne_apply, habSrc, rotFrameZ_eq_frameZ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofReal_re_lpLow, lpLow_eq_convK hN (hA j)]
  rfl

theorem habPhase_eq_frame {N : ℝ} (hN : 0 < N) (ψ : R3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) :
    UnboundedMagneticA2AmpNorms3D.habPhase ψ N U P =
      UnboundedMagneticStability3D.habPhase lpKerS ψ N (rotU U) (potC P) := by
  rw [UnboundedMagneticA2AmpNorms3D.habPhase, gsOne_eq_habSrc hN ψ U hA, rotFrameZ_eq_frameZ]
  rfl

/-! ### Operator norms through the coordinate directions -/

/-- `‖L‖ ≤ Σⱼ ‖L eⱼ‖` on `ℝ³`, any codomain. -/
theorem opNorm_le_sum_basis' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : R3 →L[ℝ] F) : ‖L‖ ≤ ∑ j, ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun e => ?_
  have he : e = ∑ j, e j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖L e‖ = ‖∑ j, e j • L (EuclideanSpace.single j (1 : ℝ))‖ := by
        conv_lhs => rw [he]
        simp [map_sum, map_smul]
    _ ≤ ∑ j, ‖e j • L (EuclideanSpace.single j (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖e‖ * ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        gcongr
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le e j :)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem norm_iteratedFDeriv_one_le_sum (f : R3 → ℂ) (x : R3) :
    ‖iteratedFDeriv ℝ 1 f x‖ ≤ ∑ i, ‖pd i f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  exact opNorm_le_sum_basis' _

theorem norm_iteratedFDeriv_two_le_sum {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ ∑ k, ∑ i, ‖pd k (pd i f) x‖ := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine (opNorm_le_sum_basis' _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (opNorm_le_sum_basis' _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  congr 1
  unfold pd
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

/-! ### The bound -/

theorem sum_Qf_le {s : ℝ} {P : MagPot} (hm : ∀ j, Measurable (P.A j)) :
    ∑ j, Qf s (potC P j) ≤ 2 * (∑ j, slobNorm s (potC P j)) ^ (3 : ℝ) := by
  calc ∑ j, Qf s (potC P j) ≤ ∑ j, 2 * slobNorm s (potC P j) ^ (3 : ℝ) :=
        Finset.sum_le_sum fun j _ => add_le_two_slobNorm s
          (Complex.measurable_ofReal.comp (hm j)).aestronglyMeasurable
    _ = 2 * ∑ j, slobNorm s (potC P j) ^ (3 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ j, slobNorm s (potC P j)) ^ (3 : ℝ) := by
        gcongr
        have e3 : ∀ y : ℝ≥0∞, y ^ (3 : ℝ) = y ^ (3 : ℕ) := fun y => by
          rw [← ENNReal.rpow_natCast]; norm_num
        simp only [e3]
        set S := ∑ j, slobNorm s (potC P j)
        calc ∑ j, slobNorm s (potC P j) ^ 3 ≤ ∑ j, slobNorm s (potC P j) * S ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [pow_succ']
                gcongr
                exact Finset.single_le_sum (f := fun j => slobNorm s (potC P j))
                  (fun _ _ => zero_le) (Finset.mem_univ j)
          _ = S ^ 3 := by rw [← Finset.sum_mul]; ring

/-- `(Σⱼ Qf s Aⱼ)^{1/3} ≤ 2 D₀` on the `D₀` ball. -/
theorem sum_Qf_rpow_le {s D₀ : ℝ} {P : MagPot} (hm : ∀ j, Measurable (P.A j))
    (ht : ∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤)
    (hD : ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀) :
    (∑ j, Qf s (potC P j)) ^ (1 / (3 : ℝ)) ≤ ENNReal.ofReal (2 * D₀) := by
  have hS : ∑ j, slobNorm s (potC P j) ≤ ENNReal.ofReal D₀ := by
    change ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ _
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun j _ => ht j),
      ENNReal.toReal_sum fun j _ => ht j]
    exact ENNReal.ofReal_le_ofReal hD
  have hD0 : 0 ≤ D₀ := le_trans (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hD
  calc (∑ j, Qf s (potC P j)) ^ (1 / (3 : ℝ))
      ≤ (2 * (∑ j, slobNorm s (potC P j)) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) :=
        ENNReal.rpow_le_rpow (sum_Qf_le hm) (by norm_num)
    _ = 2 ^ (1 / (3 : ℝ)) * ∑ j, slobNorm s (potC P j) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    _ ≤ 2 * ENNReal.ofReal D₀ := by
        gcongr
        calc (2 : ℝ≥0∞) ^ (1 / (3 : ℝ)) ≤ 2 ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := ENNReal.rpow_one 2
    _ = ENNReal.ofReal (2 * D₀) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- From `‖c⁻¹ z‖ₑ ≤ C·S` (`S ≤ ofReal B`, `B ≥ 0`) to `‖z‖ ≤ c · (C.toReal · B)`. -/
theorem norm_le_of_enorm_inv_mul_le {c : ℝ} (hc : 0 < c) {z : ℂ} {C S : ℝ≥0∞} {B : ℝ}
    (hB : 0 ≤ B) (hC : C ≠ ⊤) (hS : S ≤ ENNReal.ofReal B) (h : ‖(c : ℂ)⁻¹ * z‖ₑ ≤ C * S) :
    ‖z‖ ≤ c * (C.toReal * B) := by
  have h1 : ‖(c : ℂ)⁻¹ * z‖ₑ ≤ ENNReal.ofReal (C.toReal * B) := by
    refine h.trans ((mul_le_mul' le_rfl hS).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc] at h1
  exact h1

/-- **A2-4 (v), `HabPhiSup` at loss `0`**: `‖∇Φ‖ ≤ K N`, `‖∇²Φ‖ ≤ K N²` on all of `ℝ³`, for
every frame and every `N ≥ 1`, with `K` uniform over the potentials with
`∑ⱼ ‖Aⱼ‖_{s,3} ≤ D₀`. -/
theorem habPhiSup_zero {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {ψ : 𝓢(R3, ℂ)} {ρ : ℝ}
    (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ → HabPhiSup ψ P 0 K := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ : R3 → ℂ) := ψ.smooth ⊤
  have hb := fun i k => habPhase_bernstein lpKerS hψ hψs hs hs1 i k
  choose C hC hb using hb
  set Ct : ℝ := ∑ i, ∑ k, (C i k).toReal
  have hCt : ∀ i k, (C i k).toReal ≤ Ct := fun i k =>
    (Finset.single_le_sum (f := fun k => (C i k).toReal) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun i => ∑ k, (C i k).toReal) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg) (Finset.mem_univ i))
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ENNReal.toReal_nonneg
  set D := max D₀ 0
  refine ⟨9 * (Ct * (2 * D)), by positivity, fun P hi hm ht hD U N hN x _ => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA : AdmA (potC P) := ⟨hi, fun j => Complex.measurable_ofReal.comp (hm j)⟩
  have hQ := sum_Qf_rpow_le hm ht hD
  have hQ' : (∑ j, Qf s (potC P j)) ^ (1 / (3 : ℝ)) ≤ ENNReal.ofReal (2 * D) :=
    hQ.trans (ENNReal.ofReal_le_ofReal (by simp only [D]; linarith [le_max_left D₀ 0]))
  have hD0 : 0 ≤ 2 * D := by positivity
  rw [habPhase_eq_frame hN0 _ U hi]
  set Φ := UnboundedMagneticStability3D.habPhase lpKerS ψ N (rotU U) (potC P)
  have hΦ : ContDiff ℝ 2 Φ :=
    (contDiff_cauchyPhase (isUnitCR_frameZ (rotU U)) (contDiff_habSrc lpKerS hψ hN0 _ hi)
      (hasCompactSupport_habSrc lpKerS
        (HasCompactSupport.intro' (isCompact_closedBall 0 ρ) isClosed_closedBall
          fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)) N _ _)).of_le
      (by simp)
  -- first derivatives
  have h1 : ∀ i, ‖pd i Φ x‖ ≤ N * (Ct * (2 * D)) := fun i => by
    have := (hb i i N hN (rotU U) (potC P) hA x).2.1
    refine (norm_le_of_enorm_inv_mul_le hN0 hD0 (hC i i) hQ' this).trans ?_
    gcongr
    exact hCt i i
  -- second derivatives
  have h2 : ∀ k i, ‖pd k (pd i Φ) x‖ ≤ N ^ 2 * (Ct * (2 * D)) := fun k i => by
    have := (hb i k N hN (rotU U) (potC P) hA x).2.2
    rw [← mul_inv] at this
    have e : ((N : ℂ) * (N : ℂ))⁻¹ = (((N ^ 2 : ℝ)) : ℂ)⁻¹ := by push_cast; ring
    rw [e] at this
    refine (norm_le_of_enorm_inv_mul_le (by positivity) hD0 (hC i k) hQ' this).trans ?_
    gcongr
    exact hCt i k
  refine ⟨?_, ?_⟩
  · rw [sub_zero, Real.rpow_one]
    refine (norm_iteratedFDeriv_one_le_sum Φ x).trans ?_
    calc ∑ i, ‖pd i Φ x‖ ≤ ∑ _i : Fin 3, N * (Ct * (2 * D)) := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * (N * (Ct * (2 * D))) := by simp
      _ ≤ 9 * (Ct * (2 * D)) * N := by nlinarith [mul_nonneg (mul_nonneg hN0.le hCt0) hD0]
  · rw [sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (norm_iteratedFDeriv_two_le_sum hΦ x).trans ?_
    calc ∑ k, ∑ i, ‖pd k (pd i Φ) x‖ ≤ ∑ _k : Fin 3, ∑ _i : Fin 3, N ^ 2 * (Ct * (2 * D)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => h2 k i
      _ = 9 * (Ct * (2 * D)) * N ^ 2 := by simp; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D
