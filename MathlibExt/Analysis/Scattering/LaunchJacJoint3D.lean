/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D

/-!
# The density's Jacobian with its JOINT `(Z, Δ)` derivative (K2B-4c, step 3, part n)

`factor_bounds` differentiates the kernel factors in the pair `p = (Z, Δ) ∈ E3 × E3`: the launch
point `z(Z) = boxMapA a t c Z` moves with `Z`, the target offset with `Δ`. The `Δ`-half of the
Jacobian comparison is `LaunchDensDeriv3D` (`box_hess_le`), the `Z`-half is `LaunchJacDerivZ3D` /
`LaunchJacDerivZF3D` (`norm_jacZ_sub_le`). Here the two are put together on `X = E3 × E3`:

* `jU`, `jU'`, `hasFDerivAt_jU`: the true Jacobian `p ↦ U′(z(p.1), p.2)` has the joint derivative
  `(h, k) ↦ ∂_Z U′ h + ∂_Δ U′ k = boxUZΔ h + boxU″ k`.
* `jV`, `jV'`, `hasFDerivAt_jV`: the frozen Jacobian `p ↦ V′(own(z(p.1)), p.2)` has the joint
  derivative `frozenVZΔ h + frozenV″(own z) k` (`frozenV''_lin`: `frozenV″` is linear in the
  coefficients).
* `cmp_jointJac_entry`: each entry as an absolute `Cmp` pair on `E3 × E3` with
  `η = ε = t(4M₂‖Δ‖ + M₃/a ‖Δ‖²)`, `η′ = ε′ + 5(M₃/a) t ‖Δ‖`, `ε′ = t(4M₂ + M₃/a ‖Δ‖)`,
  `B = 1 + 2K‖Δ‖`, `L = 2K + 4(M₃/a) t ‖Δ‖`.
* `rel_jointJac_det` (headline): the determinants as a `Rel` pair on `E3 × E3` (`rel_det3`).
* `cmp_jointJac_det_inv`: the inverse against `1`. NOTE: `launchDens` carries `|det ∂_yψ|` itself,
  not the inverse (review of #1793, 02:54Z); the density factor is the determinant.

The `Z`-parts add `5(M₃/a) t ‖Δ‖` to `η′` and `4(M₃/a) t ‖Δ‖` to `L`: the same `t`-versus-`x`
scaling as the `Δ` side (second review of #1788, ADDENDUM 4, N1).
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0 e0_apply)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei ownA₁ ownA₂ ownB bendPol
  box_model_fderiv_le norm_e0)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU' frozenV')
open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D (dg dg_apply dS)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (Φ Sc boxU'' frozenV'' frozenV''_apply
  box_hess_le)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat abs_modelMat_le)
open MathlibExt.Analysis.Scattering.LaunchDensRel3D (det3 det3_eq rel_det3 Rel.toCmp)
open MathlibExt.Analysis.Scattering.LaunchDensDeriv3D (abs_bendPol_le entL boxJacMat_eq
  modelMat_eq abs_entL_le)
open MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D (boxUZΔ)
open MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D (gamZ gamZ' hasFDerivAt_gamZ frozenVZΔ
  frozenVZΔ_apply frozenV'_own_eq A₁' A₂' B' norm_jacZ_sub_le norm_frozenVZΔ_apply_le)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchJacJoint3D

/-! ## The true Jacobian -/

/-- The true Jacobian as a function of `p = (Z, Δ)`. -/
def jU (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 →L[ℝ] E3 :=
  boxU' ψ (boxMapA a t c p.1) a t p.2

/-- Its joint derivative: `(h, k) ↦ boxUZΔ h + boxU″ k`. -/
def jU' (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) :
    E3 × E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (boxUZΔ ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (boxU'' ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem jU'_apply (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p x : E3 × E3) :
    jU' ψ c a t p x = boxUZΔ ψ (boxMapA a t c p.1) a t p.2 x.1 +
      boxU'' ψ (boxMapA a t c p.1) a t p.2 x.2 := rfl

theorem hasFDerivAt_jU {ψ : E3 × E3 → E3} {c : E3} {a t : ℝ} {p : E3 × E3}
    (hψ : DifferentiableAt ℝ (fderiv ℝ ψ)
      (boxMapA a t c p.1, boxMapA a t c p.1 + diagLin (boxScaleA a t) p.2)) :
    HasFDerivAt (jU ψ c a t) (jU' ψ c a t p) p := by
  set Lq : E3 × E3 →L[ℝ] E3 × E3 :=
    (dg.comp (dS a t)).comp (ContinuousLinearMap.fst ℝ E3 E3) +
      ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)).comp (ContinuousLinearMap.snd ℝ E3 E3)
    with hLq
  have hq : HasFDerivAt (fun w : E3 × E3 => ((boxMapA a t c w.1,
      boxMapA a t c w.1 + diagLin (boxScaleA a t) w.2) : E3 × E3)) Lq p := by
    have := (Lq.hasFDerivAt (x := p)).const_add ((c, c) : E3 × E3)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp [Lq, boxMapA, dg_apply, dS, Sc]; abel
  have h := (Φ a t).hasFDerivAt.comp p (hψ.hasFDerivAt.comp p hq)
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, jU'_apply, Lq, add_apply, map_add, boxUZΔ, boxU'',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-! ## The frozen Jacobian -/

/-- `frozenV″` is linear in the bend coefficients. -/
theorem frozenV''_lin (a₁ a₂ b : ℝ) :
    frozenV'' a₁ a₂ b = a₁ • frozenV'' 1 0 0 + a₂ • frozenV'' 0 1 0 + b • frozenV'' 0 0 1 := by
  ext k h i
  simp only [frozenV''_apply, add_apply, smul_apply,
    bendPol, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- The frozen Jacobian as a function of `p = (Z, Δ)`. -/
def jV (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 →L[ℝ] E3 :=
  frozenV' (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
    (ownB a ψ (boxMapA a t c p.1)) p.2

/-- Its joint derivative: `(h, k) ↦ frozenVZΔ h + frozenV″(own z) k`. -/
def jV' (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) :
    E3 × E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (frozenVZΔ ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (frozenV'' (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
      (ownB a ψ (boxMapA a t c p.1))).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem jV'_apply (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p x : E3 × E3) :
    jV' ψ c a t p x = frozenVZΔ ψ (boxMapA a t c p.1) a t p.2 x.1 +
      frozenV'' (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
        (ownB a ψ (boxMapA a t c p.1)) x.2 := rfl

theorem hasFDerivAt_jV {ψ : E3 × E3 → E3} {c : E3} {a t : ℝ} {p : E3 × E3}
    (hψ : ContDiffAt ℝ 3 ψ (boxMapA a t c p.1, boxMapA a t c p.1)) :
    HasFDerivAt (jV ψ c a t) (jV' ψ c a t p) p := by
  have hz : HasFDerivAt (fun w : E3 × E3 => boxMapA a t c w.1)
      ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) p := by
    have := (((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt (x := p)).const_add c
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [boxMapA, dS]
  have g11 : HasFDerivAt (fun w : E3 × E3 => ownA₁ a ψ (boxMapA a t c w.1))
      ((-(1 / (2 * a))) • ((gamZ' ψ (ei 1) (ei 1) (boxMapA a t c p.1)).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))) p :=
    ((hasFDerivAt_gamZ hψ (ei 1) (ei 1)).comp p hz).const_mul (-(1 / (2 * a)))
  have g22 : HasFDerivAt (fun w : E3 × E3 => ownA₂ a ψ (boxMapA a t c w.1))
      ((-(1 / (2 * a))) • ((gamZ' ψ (ei 2) (ei 2) (boxMapA a t c p.1)).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))) p :=
    ((hasFDerivAt_gamZ hψ (ei 2) (ei 2)).comp p hz).const_mul (-(1 / (2 * a)))
  have g12 : HasFDerivAt (fun w : E3 × E3 => ownB a ψ (boxMapA a t c w.1))
      ((-(1 / (4 * a))) • ((gamZ' ψ (ei 1) (ei 2) (boxMapA a t c p.1)).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) +
        (gamZ' ψ (ei 2) (ei 1) (boxMapA a t c p.1)).comp
        ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)))) p :=
    ((((hasFDerivAt_gamZ hψ (ei 1) (ei 2)).comp p hz).add
      ((hasFDerivAt_gamZ hψ (ei 2) (ei 1)).comp p hz))).const_mul (-(1 / (4 * a)))
  have hN : ∀ N : E3 →L[ℝ] E3 →L[ℝ] E3,
      HasFDerivAt (fun w : E3 × E3 => N w.2) (N.comp (ContinuousLinearMap.snd ℝ E3 E3)) p :=
    fun N => (N.comp (ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt
  have h := (((g11.smul (hN (frozenV'' 1 0 0))).add (g22.smul (hN (frozenV'' 0 1 0)))).add
    (g12.smul (hN (frozenV'' 0 0 1)))).const_add (ContinuousLinearMap.id ℝ E3)
  have hfun : jV ψ c a t = fun w => ContinuousLinearMap.id ℝ E3 +
      (ownA₁ a ψ (boxMapA a t c w.1) • frozenV'' 1 0 0 w.2 +
      ownA₂ a ψ (boxMapA a t c w.1) • frozenV'' 0 1 0 w.2 +
      ownB a ψ (boxMapA a t c w.1) • frozenV'' 0 0 1 w.2) := by
    funext w; rw [jV, frozenV'_own_eq]
  rw [hfun]
  refine h.congr_fderiv ?_
  rw [jV', frozenV''_lin (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
    (ownB a ψ (boxMapA a t c p.1))]
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun v => ?_
  ext i
  simp only [frozenVZΔ, A₁', A₂', B', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  ring

/-! ## The entries as joint comparisons -/

/-- **One entry of the Jacobian as an absolute comparison on `E3 × E3`.** -/
theorem cmp_jointJac_entry {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) ((0 : E3), v) = v)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (boxMapA a t c Z, boxMapA a t c Z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (i j : Fin 3) :
    let z := boxMapA a t c Z
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε' := t * (4 * M₂ + M₃ / a * ‖Δ‖)
    Cmp (fun p : E3 × E3 => boxJacMat ψ (boxMapA a t c p.1) a t p.2 i j)
      (fun p : E3 × E3 => modelMat (ownA₁ a ψ (boxMapA a t c p.1))
        (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2 i j)
      ((entL i j).comp (jU' ψ c a t (Z, Δ))) ((entL i j).comp (jV' ψ c a t (Z, Δ))) (Z, Δ)
      ε (ε' + 5 * (M₃ / a) * t * ‖Δ‖) (1 + 2 * K * ‖Δ‖) (2 * K + 4 * (M₃ / a) * t * ‖Δ‖) := by
  intro z K ε ε'
  have hpt1 : (z, z) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have hpt0 : (z, z) + (0 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) = (z, z) := by simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ ψ) (z, z + diagLin (boxScaleA a t) Δ) := by
    have := hψ 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt1] at this
    exact (this.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hc3 : ContDiffAt ℝ 3 ψ (z, z) := by
    have := hψ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hpt0] at this
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := by positivity
  have hnej : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp
  have hfd : HasFDerivAt (fun p : E3 × E3 => boxJacMat ψ (boxMapA a t c p.1) a t p.2 i j)
      ((entL i j).comp (jU' ψ c a t (Z, Δ))) (Z, Δ) :=
    (entL i j).hasFDerivAt.comp (Z, Δ) (hasFDerivAt_jU (p := (Z, Δ)) hd2)
  have hgd : HasFDerivAt (fun p : E3 × E3 => modelMat (ownA₁ a ψ (boxMapA a t c p.1))
        (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2 i j)
      ((entL i j).comp (jV' ψ c a t (Z, Δ))) (Z, Δ) := by
    have h := (entL i j).hasFDerivAt.comp (Z, Δ) (hasFDerivAt_jV (p := (Z, Δ)) hc3)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact modelMat_eq _ _ _ w.2 i j
  have c1 : |boxJacMat ψ z a t Δ i j - modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j|
      ≤ ε := by
    rw [boxJacMat_eq, modelMat_eq, ← map_sub]
    refine (abs_entL_le i j _).trans ?_
    have h := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1)
    rw [hnej, mul_one] at h
    refine le_of_eq_of_le ?_ h
    congr 1
  have c2 : ‖(entL i j).comp (jU' ψ c a t (Z, Δ)) - (entL i j).comp (jV' ψ c a t (Z, Δ))‖ ≤
      ε' + 5 * (M₃ / a) * t * ‖Δ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_sub, Real.norm_eq_abs]
    refine (abs_entL_le i j _).trans ?_
    have e : (jU' ψ c a t (Z, Δ) x - jV' ψ c a t (Z, Δ) x) (EuclideanSpace.single j 1) =
        (boxUZΔ ψ z a t Δ x.1 (EuclideanSpace.single j 1) -
          frozenVZΔ ψ z a t Δ x.1 (EuclideanSpace.single j 1)) +
        (boxU'' ψ z a t Δ x.2 (EuclideanSpace.single j 1) -
          frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) x.2
            (EuclideanSpace.single j 1)) := by
      rw [jU'_apply, jV'_apply, sub_apply, add_apply,
        add_apply]
      abel
    rw [e]
    have hZ := norm_jacZ_sub_le ha ht hat hG1 hψ hM₃ x.1 (EuclideanSpace.single j 1)
    have hD := box_hess_le ha ht hat hM₂ hψ hM₃ x.2 (EuclideanSpace.single j 1)
    rw [hnej, mul_one] at hZ hD
    have n1 := norm_fst_le x; have n2 := norm_snd_le x
    have hx := norm_nonneg x
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 5 * (M₃ / a) * t * ‖Δ‖ * ‖x.1‖ + ε' * ‖x.2‖ := add_le_add hZ hD
      _ ≤ 5 * (M₃ / a) * t * ‖Δ‖ * ‖x‖ + ε' * ‖x‖ := by gcongr
      _ = _ := by ring
  have c3 : |modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ i j| ≤ 1 + 2 * K * ‖Δ‖ :=
    abs_modelMat_le _ _ _ Δ i j
  have c4 : ‖(entL i j).comp (jV' ψ c a t (Z, Δ))‖ ≤ 2 * K + 4 * (M₃ / a) * t * ‖Δ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    refine (abs_entL_le i j _).trans ?_
    rw [jV'_apply, add_apply]
    have hM₃z : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃ := by
      simpa using hM₃ 0 ⟨le_rfl, zero_le_one⟩
    have hZ := norm_frozenVZΔ_apply_le ha ht hat hM₃z Δ x.1 (EuclideanSpace.single j 1)
    have hD : ‖frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) x.2
        (EuclideanSpace.single j 1)‖ ≤ 2 * K * ‖x.2‖ := by
      rw [frozenV''_apply, norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
      have := abs_bendPol_le (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) x.2
        (EuclideanSpace.single j 1)
      rw [hnej, mul_one] at this
      exact this
    rw [hnej, mul_one] at hZ
    have n1 := norm_fst_le x; have n2 := norm_snd_le x
    have hx := norm_nonneg x
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 4 * (M₃ / a) * t * ‖Δ‖ * ‖x.1‖ + 2 * K * ‖x.2‖ := add_le_add hZ hD
      _ ≤ 4 * (M₃ / a) * t * ‖Δ‖ * ‖x‖ + 2 * K * ‖x‖ := by gcongr
      _ = _ := by ring
  exact ⟨hfd, hgd, c1, c2, c3, c4⟩

/-- **Headline: the Jacobian determinants as a relative comparison on `E3 × E3`.** -/
theorem rel_jointJac_det {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) ((0 : E3), v) = v)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (boxMapA a t c Z, boxMapA a t c Z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    let z := boxMapA a t c Z
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let η' := t * (4 * M₂ + M₃ / a * ‖Δ‖) + 5 * (M₃ / a) * t * ‖Δ‖
    let G := 1 + 2 * K * ‖Δ‖ + ε + 1
    let L := 2 * K + 4 * (M₃ / a) * t * ‖Δ‖ + η'
    ∃ D₁ D₀ : E3 × E3 →L[ℝ] ℝ,
      Rel (fun p : E3 × E3 => (boxJacMat ψ (boxMapA a t c p.1) a t p.2).det)
        (fun p : E3 × E3 => (modelMat (ownA₁ a ψ (boxMapA a t c p.1))
          (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2).det) D₁ D₀ (Z, Δ)
        (6 * (G * G * G)) (ε + ε + ε)
        ((ε + ε) * L + η' + ε * (L + L) + (ε * L + η' + ε * L + η')) (L + L + L) := by
  intro z K ε η' G L
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := by positivity
  have hε : 0 ≤ ε := by positivity
  have hη' : 0 ≤ η' := by positivity
  have hL : 0 ≤ L := by positivity
  obtain ⟨D₁, D₀, r⟩ := rel_det3 (X := E3 × E3)
    (A := fun i j p => boxJacMat ψ (boxMapA a t c p.1) a t p.2 i j)
    (B := fun i j p => modelMat (ownA₁ a ψ (boxMapA a t c p.1))
      (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2 i j) hε hη' hL
    (fun i j => Rel.of_cmp (cmp_jointJac_entry ha ht hat hψ1 hG1 hM₂ hψ hM₃ i j))
  have e1 : (fun p : E3 × E3 => (boxJacMat ψ (boxMapA a t c p.1) a t p.2).det) =
      fun p => det3 fun i j => boxJacMat ψ (boxMapA a t c p.1) a t p.2 i j := by
    funext p; exact det3_eq _
  have e2 : (fun p : E3 × E3 => (modelMat (ownA₁ a ψ (boxMapA a t c p.1))
      (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2).det) =
      fun p => det3 fun i j => modelMat (ownA₁ a ψ (boxMapA a t c p.1))
        (ownA₂ a ψ (boxMapA a t c p.1)) (ownB a ψ (boxMapA a t c p.1)) p.2 i j := by
    funext p; exact det3_eq _
  rw [e1, e2]
  exact ⟨D₁, D₀, r⟩

/-- **The inverse determinant** against `1` on `E3 × E3` (generic in the space). -/
theorem cmp_jointJac_det_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {f' g' : X →L[ℝ] ℝ} {p : X} {G η η' L : ℝ}
    (h : Rel f g f' g' p G η η' L) (hg1 : g p = 1) (hsmall : η * G ≤ 1 / 2) :
    Cmp (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) ((-(f p ^ 2)⁻¹) • f') ((-(g p ^ 2)⁻¹) • g') p
      (4 / 1 ^ 2 * (η * G)) (16 / 1 ^ 3 * (η * G) * (L * G + η' * G) + 4 / 1 ^ 2 * (η' * G))
      (1 / 1) (4 / 1 ^ 2 * (L * G)) :=
  (Rel.toCmp h).inv one_pos (by rw [hg1, abs_one]) hsmall

end MathlibExt.Analysis.Scattering.LaunchJacJoint3D
