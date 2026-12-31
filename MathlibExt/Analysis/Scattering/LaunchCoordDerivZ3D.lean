/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-!
# The `Z`-half of the launch-coordinate derivatives (rung K2B-4c, step 3, part e, item 1)

`LaunchCoordDeriv3D` compares the `Δ`-derivatives of the true and frozen launch vectors. Here the
launch point moves: `z(Z) = c + diag(s) Z` (`boxMapA a t c`) at a FIXED box offset `Δ`.

* True: `U(Z) = diag(s)⁻¹ ψ(z, z + diag(s) Δ)`, `U′ h = diag(s)⁻¹ Dψ(z, z + D)(H, H)`,
  `H = diag(s) h`. Along the diagonal `ψ(x, x) = 0` and `∂_yψ(x, x) = id` (for all `x` near `z`),
  so `Dψ(z, z)(k, k) = 0` and `D²ψ(z, z)((k, k), (0, v)) = 0` (`diag_facts`); the Taylor
  remainder then gives `‖U′‖ ≤ (M₃/a) t ‖Δ‖²` (`norm_boxUZ'_le`).
* Frozen: `V(Z) = frozenPsi(own(z)) 0 Δ = Δ + (1/(2a)) β(z) e₀`, `β(z) = D²ψ(z,z)((0,Δ′),(0,Δ′))₀`
  (`ownBend_eq`), so `‖V′‖ ≤ (M₃/(2a)) t ‖Δ‖²` (`norm_frozenVZ'_le`).
* Both are `O(t ‖Δ‖²)` SEPARATELY; no cancellation is needed, since `factor_bounds` asks only
  `η′ ≤ C₂ x` with the envelope paying polynomials in `‖Δ‖`.
* Headline `box_launch_lam_fderivZ_le`: the `Z`-derivatives of the true and frozen slopes `λ` at
  fixed `Δ` differ by `32 (1+|λ|) δ/|Δ′|² (L + δ′) + (1+|λ|)/|Δ′| · δ′` with
  `δ′ = (3/2)(M₃/a) t ‖Δ‖²`, `L = (M₃/(2a)) t ‖Δ‖²`.

The kernel's full derivative in `(Z, Y)` (with `Δ = Y − Z`) is this `Z`-half plus the `Δ`-half of
`LaunchCoordDeriv3D` composed with `(Z, Y) ↦ Y − Z`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (lD boxU launch_cylL_fderiv)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (bil bil_apply ownA₁ ownA₂ ownB box_model_le
  taylor1_remainder_le ownBend_eq tan norm_tan_le norm_e0)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0 bendQ frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D

/-- The diagonal embedding `k ↦ (k, k)`. -/
def dg : E3 →L[ℝ] E3 × E3 := (ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)

theorem dg_apply (k : E3) : dg k = (k, k) := rfl

/-- `diag(s)` as a continuous linear map. -/
def dS (a t : ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (diagLin (boxScaleA a t))

/-- `diag(s)⁻¹` as a continuous linear map. -/
def dSi (a t : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap (diagLin (fun i => (boxScaleA a t i)⁻¹))

theorem abs_boxScaleA_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1) (i : Fin 3) :
    |boxScaleA a t i| ≤ t := by
  fin_cases i <;> simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
  nlinarith

theorem abs_boxScaleA_inv_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a * t ≤ 1) (i : Fin 3) :
    |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := by
  have h1 : t⁻¹ ≤ (a * t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ ht (by positivity)]; nlinarith
  fin_cases i <;> simp only [boxScaleA, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, abs_inv]
  · rw [abs_of_pos (by positivity : 0 < a * t ^ 2)]
  · rw [abs_of_pos ht]; exact h1
  · rw [abs_of_pos ht]; exact h1

/-! ## Two consequences of the diagonal identities -/

/-- From `ψ(x, x) = 0` and `∂_yψ(x, x) = id` near `z`: `Dψ(z, z)(k, k) = 0` and
`D²ψ(z, z)((k, k), (0, v)) = 0`. -/
theorem diag_facts {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z))
    (h0 : ∀ᶠ x in 𝓝 z, ψ (x, x) = 0)
    (h1 : ∀ᶠ x in 𝓝 z, ∀ v : E3, fderiv ℝ ψ (x, x) ((0 : E3), v) = v) :
    (∀ k : E3, fderiv ℝ ψ (z, z) (k, k) = 0) ∧
    (∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0) := by
  have hdg : ∀ x : E3, HasFDerivAt (fun x : E3 => ((x, x) : E3 × E3)) dg x := fun x =>
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  refine ⟨fun k => ?_, fun k v => ?_⟩
  · have hd : HasFDerivAt (fun x : E3 => ψ (x, x)) ((fderiv ℝ ψ (z, z)).comp dg) z :=
      (hψ.differentiableAt (by norm_num)).hasFDerivAt.comp
        (f := fun x : E3 => ((x, x) : E3 × E3)) z (hdg z)
    have h0' : HasFDerivAt (fun x : E3 => ψ (x, x)) (0 : E3 →L[ℝ] E3) z :=
      (hasFDerivAt_const (0 : E3) z).congr_of_eventuallyEq h0
    have := congrArg (fun L : E3 →L[ℝ] E3 => L k) (hd.unique h0')
    simpa [dg_apply] using this
  · have hf : DifferentiableAt ℝ (fderiv ℝ ψ) (z, z) :=
      (hψ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hd : HasFDerivAt (fun x : E3 => fderiv ℝ ψ (x, x) ((0 : E3), v))
        (((fderiv ℝ (fderiv ℝ ψ) (z, z)).comp dg).flip ((0 : E3), v)) z := by
      have := (hf.hasFDerivAt.comp (f := fun x : E3 => ((x, x) : E3 × E3)) z (hdg z)).clm_apply
        (hasFDerivAt_const ((0 : E3), v) z)
      simpa using this
    have h1' : HasFDerivAt (fun x : E3 => fderiv ℝ ψ (x, x) ((0 : E3), v)) (0 : E3 →L[ℝ] E3) z :=
      (hasFDerivAt_const v z).congr_of_eventuallyEq (h1.mono fun x hx => hx v)
    have := congrArg (fun L : E3 →L[ℝ] E3 => L k) (hd.unique h1')
    simpa [dg_apply] using this

/-! ## The true launch vector -/

/-- The `Z`-derivative of `U` at fixed `Δ`: `h ↦ diag(s)⁻¹ Dψ(z, z + D)(H, H)`. -/
def boxUZ' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 :=
  (dSi a t).comp ((fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)).comp (dg.comp (dS a t)))

theorem hasFDerivAt_boxUZ {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t : ℝ}
    (hψ : DifferentiableAt ℝ ψ (boxMapA a t c Z, boxMapA a t c Z + diagLin (boxScaleA a t) Δ)) :
    HasFDerivAt (fun Z => boxU ψ (boxMapA a t c Z) a t Δ)
      (boxUZ' ψ (boxMapA a t c Z) a t Δ) Z := by
  have hin : HasFDerivAt (fun Z : E3 => ((boxMapA a t c Z, boxMapA a t c Z +
      diagLin (boxScaleA a t) Δ) : E3 × E3)) (dg.comp (dS a t)) Z := by
    have := ((dg.comp (dS a t)).hasFDerivAt (x := Z)).const_add
      ((c, c + diagLin (boxScaleA a t) Δ) : E3 × E3)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp [boxMapA, dg_apply, dS]; abel
  exact (dSi a t).hasFDerivAt.comp Z (hψ.hasFDerivAt.comp Z hin)

/-- **The true `Z`-derivative is `O(t ‖Δ‖²)`.** -/
theorem norm_boxUZ'_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hG0 : ∀ k : E3, fderiv ℝ ψ (z, z) (k, k) = 0)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    ‖boxUZ' ψ z a t Δ‖ ≤ M₃ / a * t * ‖Δ‖ ^ 2 := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hs := abs_boxScaleA_le ha ht hat
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hsym := (hψ 0 ⟨le_rfl, zero_le_one⟩).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  simp only [zero_smul, add_zero] at hsym
  set R := fderiv ℝ ψ (z, z + D) - (fderiv ℝ ψ (z, z) + fderiv ℝ (fderiv ℝ ψ) (z, z) ((0 : E3), D))
    with hRdef
  have hR : ‖R‖ ≤ M₃ * ‖D‖ ^ 2 := by
    have : CompleteSpace (E3 × E3 →L[ℝ] E3) := ContinuousLinearMap.instCompleteSpace
    have hpair : ((z, z) : E3 × E3) + ((0 : E3), D) = (z, z + D) := by ext <;> simp
    have h1 := taylor1_remainder_le (f := fderiv ℝ ψ) (x := (z, z)) (y := ((0 : E3), D)) (M := M₃)
      (fun r hr => (hψ r hr).fderiv_right (m := 2) (by norm_num))
      (fun r hr => by rw [norm_iteratedFDeriv_fderiv]; exact hM₃ r hr)
    rw [hpair] at h1
    have hn : ‖((0 : E3), D)‖ = ‖D‖ := by simp [Prod.norm_def]
    rwa [hn] at h1
  have hinv : ∀ i, |(boxScaleA a t i)⁻¹| ≤ (a * t ^ 2)⁻¹ := abs_boxScaleA_inv_le ha ht hat
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set H := diagLin (boxScaleA a t) h
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  have hval : fderiv ℝ ψ (z, z + D) (H, H) = R (H, H) := by
    have e : fderiv ℝ ψ (z, z + D) = R + (fderiv ℝ ψ (z, z) +
        fderiv ℝ (fderiv ℝ ψ) (z, z) ((0 : E3), D)) := by rw [hRdef]; abel
    rw [e]
    simp only [add_apply, hG0]
    rw [hsym ((0 : E3), D) (H, H), hG1]; simp
  have hRHH : ‖R (H, H)‖ ≤ M₃ * ‖D‖ ^ 2 * ‖H‖ := by
    have hn : ‖((H, H) : E3 × E3)‖ = ‖H‖ := by simp [Prod.norm_def]
    calc ‖R (H, H)‖ ≤ ‖R‖ * ‖((H, H) : E3 × E3)‖ := R.le_opNorm _
      _ ≤ M₃ * ‖D‖ ^ 2 * ‖H‖ := by rw [hn]; gcongr
  have happ : boxUZ' ψ z a t Δ h = diagLin (fun i => (boxScaleA a t i)⁻¹) (R (H, H)) := by
    simp only [boxUZ', ContinuousLinearMap.comp_apply, dg_apply, dS, dSi,
      LinearMap.coe_toContinuousLinearMap']
    rw [← hval]
  rw [happ]
  have hat2 : 0 < a * t ^ 2 := by positivity
  calc _ ≤ (a * t ^ 2)⁻¹ * ‖R (H, H)‖ := BoxCurveTaylor3D.norm_diagLin_le hinv _
    _ ≤ (a * t ^ 2)⁻¹ * (M₃ * (t * ‖Δ‖) ^ 2 * (t * ‖h‖)) := by
        gcongr
        exact hRHH.trans (by gcongr)
    _ = M₃ / a * t * ‖Δ‖ ^ 2 * ‖h‖ := by field_simp

/-! ## The frozen launch vector -/

/-- `β(z) = D²ψ(z, z)((0, Δ′), (0, Δ′))₀`, the own bend at `z` up to `−1/(2a)`. -/
def betaZ (ψ : E3 × E3 → E3) (Δ z : E3) : ℝ := bil ψ z (tan Δ) (tan Δ) 0

/-- The fixed pair of arguments `((0, Δ′), (0, Δ′))`. -/
def wpair (Δ : E3) : Fin 2 → E3 × E3 := ![((0 : E3), tan Δ), ((0 : E3), tan Δ)]

theorem betaZ_eq (ψ : E3 × E3 → E3) (Δ z : E3) :
    betaZ ψ Δ z = iteratedFDeriv ℝ 2 ψ (z, z) (wpair Δ) 0 := by
  rw [betaZ, iteratedFDeriv_two_apply, bil_apply]; rfl

/-- Its derivative `k ↦ D³ψ(z, z)((k, k), (0, Δ′), (0, Δ′))₀`. -/
def betaZ' (ψ : E3 × E3 → E3) (Δ z : E3) : E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3 × E3) E3 (wpair Δ)).comp
      ((fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)).comp dg))

theorem betaZ'_apply (ψ : E3 × E3 → E3) (Δ z k : E3) :
    betaZ' ψ Δ z k = fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z) (k, k) (wpair Δ) 0 := by
  simp [betaZ', dg_apply]

theorem hasFDerivAt_betaZ {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z)) (Δ : E3) :
    HasFDerivAt (betaZ ψ Δ) (betaZ' ψ Δ z) z := by
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 ψ) (z, z) :=
    (hψ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num)
  have hdg : HasFDerivAt (fun x : E3 => ((x, x) : E3 × E3)) dg z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_id z)
  have hc := h2.hasFDerivAt.comp (f := fun x : E3 => ((x, x) : E3 × E3)) z hdg
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3 × E3) E3
    (wpair Δ)).hasFDerivAt.comp z hc
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp z h3
  have hfun : betaZ ψ Δ = fun x => iteratedFDeriv ℝ 2 ψ (x, x) (wpair Δ) 0 := by
    funext x; exact betaZ_eq ψ Δ x
  rw [hfun]
  exact h4

theorem abs_betaZ'_apply_le {ψ : E3 × E3 → E3} {z : E3} {M₃ : ℝ}
    (hM₃ : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃) (Δ k : E3) :
    |betaZ' ψ Δ z k| ≤ M₃ * ‖k‖ * ‖Δ‖ ^ 2 := by
  have hn3 : ‖fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)‖ = ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ :=
    norm_fderiv_iteratedFDeriv
  set T := fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)
  have hk : ‖((k, k) : E3 × E3)‖ = ‖k‖ := by simp [Prod.norm_def]
  have hw : ‖((0 : E3), tan Δ)‖ ≤ ‖Δ‖ := by
    simp only [Prod.norm_def, norm_zero]; exact max_le (norm_nonneg _) (norm_tan_le Δ)
  have hprod : ∏ i : Fin 2, ‖wpair Δ i‖ ≤ ‖Δ‖ ^ 2 := by
    simp only [Fin.prod_univ_two, wpair, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
    exact mul_le_mul hw hw (norm_nonneg _) (norm_nonneg _)
  rw [betaZ'_apply]
  calc _ ≤ ‖T (k, k) (wpair Δ)‖ :=
        MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.abs_apply_le _ 0
    _ ≤ ‖T (k, k)‖ * ∏ i : Fin 2, ‖wpair Δ i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (‖T‖ * ‖((k, k) : E3 × E3)‖) * ‖Δ‖ ^ 2 := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M₃ * ‖k‖) * ‖Δ‖ ^ 2 := by
        rw [hn3, hk]; gcongr
    _ = _ := by ring

/-- The frozen `Z`-derivative `h ↦ (1/(2a)) β′(z)(diag(s) h) e₀`. -/
def frozenVZ' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 :=
  (((1 / (2 * a)) • betaZ' ψ Δ z).smulRight e0).comp (dS a t)

theorem frozenPsi_own_eq {a : ℝ} (ha : a ≠ 0) (ψ : E3 × E3 → E3) (z Δ : E3) :
    frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ =
      Δ + (1 / (2 * a) * betaZ ψ Δ z) • e0 := by
  rw [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozenPsi, sub_zero, ownBend_eq ha]
  simp only [betaZ]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; ring

theorem hasFDerivAt_frozenVZ {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t : ℝ} (ha : a ≠ 0)
    (hψ : ContDiffAt ℝ 3 ψ (boxMapA a t c Z, boxMapA a t c Z)) :
    HasFDerivAt (fun Z => frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
        (ownB a ψ (boxMapA a t c Z)) 0 Δ)
      (frozenVZ' ψ (boxMapA a t c Z) a t Δ) Z := by
  have hz : HasFDerivAt (boxMapA a t c) (dS a t) Z := by
    have := ((dS a t).hasFDerivAt (x := Z)).const_add c
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [boxMapA, dS]
  have hb := ((hasFDerivAt_betaZ hψ Δ).comp Z hz).const_mul (1 / (2 * a))
  have h := (hb.smul_const e0).const_add Δ
  have hfun : (fun Z => frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) 0 Δ) =
      fun Z => Δ + (1 / (2 * a) * betaZ ψ Δ (boxMapA a t c Z)) • e0 := by
    funext Z; exact frozenPsi_own_eq ha ψ _ Δ
  rw [hfun]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  simp [frozenVZ']

theorem norm_frozenVZ'_le {ψ : E3 × E3 → E3} {z : E3} {a t M₃ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hat : a * t ≤ 1) (hM₃ : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃) (Δ : E3) :
    ‖frozenVZ' ψ z a t Δ‖ ≤ M₃ / (2 * a) * t * ‖Δ‖ ^ 2 := by
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans hM₃
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hH : ‖diagLin (boxScaleA a t) h‖ ≤ t * ‖h‖ :=
    BoxCurveTaylor3D.norm_diagLin_le (abs_boxScaleA_le ha ht hat) h
  simp only [frozenVZ', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, dS, LinearMap.coe_toContinuousLinearMap']
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a))]
  calc _ ≤ 1 / (2 * a) * (M₃ * ‖diagLin (boxScaleA a t) h‖ * ‖Δ‖ ^ 2) := by
        gcongr; exact abs_betaZ'_apply_le hM₃ Δ _
    _ ≤ 1 / (2 * a) * (M₃ * (t * ‖h‖) * ‖Δ‖ ^ 2) := by gcongr
    _ = _ := by field_simp

/-! ## Headline -/

/-- **Item 1, `Z`-half, headline.** At a fixed box offset `Δ` off the normal axis, with the
diagonal identities `ψ(x,x) = 0`, `∂_yψ(x,x) = id` near the launch point `z = boxMapA a t c Z`
and the hypotheses of `box_model_le` there (including `hsmall`), the true and frozen slopes are
differentiable in `Z` and their `Z`-derivatives differ by
`32 (1 + |λ|) δ/|Δ′|² · (L + δ′) + (1 + |λ|)/|Δ′| · δ′` with `δ = t (2M₂|Δ|² + M₃/(2a)|Δ|³)`,
`L = M₃/(2a) t |Δ|²`, `δ′ = (M₃/a + M₃/(2a)) t |Δ|²`. -/
theorem box_launch_lam_fderivZ_le {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (h0 : ∀ᶠ x in 𝓝 (boxMapA a t c Z), ψ (x, x) = 0)
    (h1 : ∀ᶠ x in 𝓝 (boxMapA a t c Z), ∀ v : E3, fderiv ℝ ψ (x, x) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (boxMapA a t c Z, boxMapA a t c Z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ
      ((boxMapA a t c Z, boxMapA a t c Z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    HasFDerivAt (fun Z => cylL (boxU ψ (boxMapA a t c Z) a t Δ))
      ((lD (boxU ψ (boxMapA a t c Z) a t Δ)).comp (boxUZ' ψ (boxMapA a t c Z) a t Δ)) Z ∧
    HasFDerivAt (fun Z => cylL (frozenPsi (ownA₁ a ψ (boxMapA a t c Z))
        (ownA₂ a ψ (boxMapA a t c Z)) (ownB a ψ (boxMapA a t c Z)) 0 Δ))
      ((lD (frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
        (ownB a ψ (boxMapA a t c Z)) 0 Δ)).comp (frozenVZ' ψ (boxMapA a t c Z) a t Δ)) Z ∧
    ‖(lD (boxU ψ (boxMapA a t c Z) a t Δ)).comp (boxUZ' ψ (boxMapA a t c Z) a t Δ) -
        (lD (frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
          (ownB a ψ (boxMapA a t c Z)) 0 Δ)).comp (frozenVZ' ψ (boxMapA a t c Z) a t Δ)‖ ≤
      32 * (1 + |cylL (frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
          (ownB a ψ (boxMapA a t c Z)) 0 Δ)|) *
          (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / (Δ 1 ^ 2 + Δ 2 ^ 2) *
          (M₃ / (2 * a) * t * ‖Δ‖ ^ 2 + (M₃ / a * t * ‖Δ‖ ^ 2 + M₃ / (2 * a) * t * ‖Δ‖ ^ 2)) +
        (1 + |cylL (frozenPsi (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
          (ownB a ψ (boxMapA a t c Z)) 0 Δ)|) / √(Δ 1 ^ 2 + Δ 2 ^ 2) *
          (M₃ / a * t * ‖Δ‖ ^ 2 + M₃ / (2 * a) * t * ‖Δ‖ ^ 2) := by
  set z := boxMapA a t c Z
  have hψz : ContDiffAt ℝ 3 ψ (z, z) := by simpa using hψ 0 ⟨le_rfl, zero_le_one⟩
  have hM₃z : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃ := by simpa using hM₃ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hG0, hG1⟩ := diag_facts hψz h0 h1
  have hψ0 : ψ (z, z) = 0 := h0.self_of_nhds
  have hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v := h1.self_of_nhds
  have hpt : (z, z) + (1 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) =
      (z, z + diagLin (boxScaleA a t) Δ) := by ext <;> simp
  have hd : DifferentiableAt ℝ ψ (z, z + diagLin (boxScaleA a t) Δ) := by
    have := hψ 1 ⟨zero_le_one, le_rfl⟩
    rw [hpt] at this
    exact this.differentiableAt (by norm_num)
  have hsv := frozen_cylS (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
  have hrp : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hsq : √(Δ 1 ^ 2 + Δ 2 ^ 2) ^ 2 = Δ 1 ^ 2 + Δ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hδ := box_model_le ha ht hat hψ0 hψ1 hM₂ hψ hM₃
  have hU := norm_boxUZ'_le ha ht hat hG0 hG1 hψ hM₃
  have hV := norm_frozenVZ'_le ha ht hat hM₃z Δ
  have hUV : ‖boxUZ' ψ z a t Δ - frozenVZ' ψ z a t Δ‖ ≤
      M₃ / a * t * ‖Δ‖ ^ 2 + M₃ / (2 * a) * t * ‖Δ‖ ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add hU hV)
  have h := launch_cylL_fderiv (hasFDerivAt_boxUZ (c := c) (Z := Z) hd)
    (hasFDerivAt_frozenVZ (c := c) (Z := Z) (Δ := Δ) ha.ne' hψz)
    (hsv ▸ hrp) hδ (hsv ▸ hsmall) hV hUV
  rw [hsv, hsq] at h
  exact h

end MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D
