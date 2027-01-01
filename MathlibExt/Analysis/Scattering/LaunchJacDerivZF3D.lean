/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D
public import MathlibExt.Analysis.Scattering.LaunchDensDeriv3D

/-!
# The `Z`-half of the density: the frozen Jacobian (K2B-4c, step 3, part m)

The frozen Jacobian is `V′ = frozenV′(own(z)) Δ = id + frozenV″(own(z)) Δ`
(`LaunchJacDeriv3D.frozenV'_eq`). It depends on `z` only through the own bend coefficients
`A₁ = −(1/(2a)) γ₁₁`, `A₂ = −(1/(2a)) γ₂₂`, `B = −(1/(4a))(γ₁₂ + γ₂₁)`, with
`γᵤᵥ(z) = D²ψ(z,z)((0,u),(0,v))₀`.
* `gamZ`, `hasFDerivAt_gamZ`, `abs_gamZ'_apply_le`: `γᵤᵥ` is differentiable with
  `|γ′ᵤᵥ k| ≤ M₃ ‖k‖ ‖u‖ ‖v‖` (the two-argument form of `LaunchCoordDerivZ3D.betaZ`).
* `frozenV'_own_eq`: `V′ = id + A₁ N₁ + A₂ N₂ + B N₃` with the fixed maps `Nᵢ = frozenV″(eᵢ) Δ`.
* `hasFDerivAt_frozenV'_Z`: the `Z`-derivative `frozenVZΔ` of `Z ↦ V′(z(Z))`,
  `frozenVZΔ_apply`: `h ↦ (k ↦ −bendPol(A₁′H, A₂′H, B′H) Δ k · e₀)`, `H = diag(s) h`.
* `norm_frozenVZΔ_apply_le`: `‖frozenVZΔ h k‖ ≤ 4 (M₃/a) t ‖Δ‖ ‖h‖ ‖k‖`, the size of the true
  side (`LaunchJacDerivZ3D.norm_boxUZΔ_apply_le`). So `‖∂_Z U′ − ∂_Z V′‖ ≤ 5 (M₃/a) t ‖Δ‖ ‖h‖ ‖k‖`
  with no cancellation needed (`norm_jacZ_sub_le`).
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0 e0_apply)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei bil bil_apply ownA₁ ownA₂ ownB bendPol
  abs_apply_le norm_e0)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU' frozenV')
open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D (dg dg_apply dS abs_boxScaleA_le)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (frozenV'' frozenV''_apply frozenV'_eq)
open MathlibExt.Analysis.Scattering.LaunchDensDeriv3D (abs_bendPol_le)
open MathlibExt.Analysis.Scattering.LaunchJacDerivZ3D (boxUZΔ norm_boxUZΔ_apply_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D

/-! ## The second derivatives along the diagonal -/

/-- `γᵤᵥ(z) = D²ψ(z, z)((0, u), (0, v))₀`. -/
def gamZ (ψ : E3 × E3 → E3) (u v z : E3) : ℝ := bil ψ z u v 0

def upair (u v : E3) : Fin 2 → E3 × E3 := ![((0 : E3), u), ((0 : E3), v)]

theorem gamZ_eq (ψ : E3 × E3 → E3) (u v z : E3) :
    gamZ ψ u v z = iteratedFDeriv ℝ 2 ψ (z, z) (upair u v) 0 := by
  rw [gamZ, iteratedFDeriv_two_apply, bil_apply]; rfl

def gamZ' (ψ : E3 × E3 → E3) (u v z : E3) : E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3 × E3) E3 (upair u v)).comp
      ((fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)).comp dg))

theorem gamZ'_apply (ψ : E3 × E3 → E3) (u v z k : E3) :
    gamZ' ψ u v z k = fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z) (k, k) (upair u v) 0 := by
  simp [gamZ', dg_apply]

theorem hasFDerivAt_gamZ {ψ : E3 × E3 → E3} {z : E3} (hψ : ContDiffAt ℝ 3 ψ (z, z)) (u v : E3) :
    HasFDerivAt (gamZ ψ u v) (gamZ' ψ u v z) z := by
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 ψ) (z, z) :=
    (hψ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num)
  have hdg : HasFDerivAt (fun x : E3 => ((x, x) : E3 × E3)) dg z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_id z)
  have hc := h2.hasFDerivAt.comp (f := fun x : E3 => ((x, x) : E3 × E3)) z hdg
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3 × E3) E3
    (upair u v)).hasFDerivAt.comp z hc
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp z h3
  have hfun : gamZ ψ u v = fun x => iteratedFDeriv ℝ 2 ψ (x, x) (upair u v) 0 := by
    funext x; exact gamZ_eq ψ u v x
  rw [hfun]
  exact h4

theorem abs_gamZ'_apply_le {ψ : E3 × E3 → E3} {z : E3} {M₃ : ℝ}
    (hM₃ : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃) (u v k : E3) :
    |gamZ' ψ u v z k| ≤ M₃ * ‖k‖ * ‖u‖ * ‖v‖ := by
  have hn3 : ‖fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)‖ = ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ :=
    norm_fderiv_iteratedFDeriv
  set T := fderiv ℝ (iteratedFDeriv ℝ 2 ψ) (z, z)
  have hk : ‖((k, k) : E3 × E3)‖ = ‖k‖ := by simp [Prod.norm_def]
  have hprod : ∏ i : Fin 2, ‖upair u v i‖ = ‖u‖ * ‖v‖ := by
    simp [Fin.prod_univ_two, upair, Prod.norm_def]
  rw [gamZ'_apply]
  calc _ ≤ ‖T (k, k) (upair u v)‖ := abs_apply_le _ 0
    _ ≤ ‖T (k, k)‖ * ∏ i : Fin 2, ‖upair u v i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (‖T‖ * ‖((k, k) : E3 × E3)‖) * (‖u‖ * ‖v‖) := by
        rw [hprod]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M₃ * ‖k‖) * (‖u‖ * ‖v‖) := by rw [hn3, hk]; gcongr
    _ = _ := by ring

/-! ## The frozen Jacobian as an affine function of the coefficients -/

theorem frozenV'_own_eq (a₁ a₂ b : ℝ) (Δ : E3) :
    frozenV' a₁ a₂ b Δ = ContinuousLinearMap.id ℝ E3 + (a₁ • frozenV'' 1 0 0 Δ +
      a₂ • frozenV'' 0 1 0 Δ + b • frozenV'' 0 0 1 Δ) := by
  rw [frozenV'_eq]
  congr 1
  ext k i
  simp only [frozenV''_apply, add_apply, smul_apply,
    bendPol]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- The `Z`-derivatives of the own coefficients. -/
def A₁' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) : E3 →L[ℝ] ℝ :=
  ((-(1 / (2 * a))) • gamZ' ψ (ei 1) (ei 1) z).comp (dS a t)
def A₂' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) : E3 →L[ℝ] ℝ :=
  ((-(1 / (2 * a))) • gamZ' ψ (ei 2) (ei 2) z).comp (dS a t)
def B' (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) : E3 →L[ℝ] ℝ :=
  ((-(1 / (4 * a))) • (gamZ' ψ (ei 1) (ei 2) z + gamZ' ψ (ei 2) (ei 1) z)).comp (dS a t)

/-- The `Z`-derivative of the frozen Jacobian. -/
def frozenVZΔ (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (A₁' ψ z a t).smulRight (frozenV'' 1 0 0 Δ) + (A₂' ψ z a t).smulRight (frozenV'' 0 1 0 Δ) +
    (B' ψ z a t).smulRight (frozenV'' 0 0 1 Δ)

theorem frozenVZΔ_apply (ψ : E3 × E3 → E3) (z : E3) (a t : ℝ) (Δ h k : E3) :
    frozenVZΔ ψ z a t Δ h k =
      -(bendPol (A₁' ψ z a t h) (A₂' ψ z a t h) (B' ψ z a t h) Δ k • e0) := by
  simp only [frozenVZΔ, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, frozenV''_apply]
  ext i
  simp only [bendPol, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_frozenV'_Z {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ (boxMapA a t c Z, boxMapA a t c Z)) :
    HasFDerivAt (fun Z => frozenV' (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
        (ownB a ψ (boxMapA a t c Z)) Δ)
      (frozenVZΔ ψ (boxMapA a t c Z) a t Δ) Z := by
  have hz : HasFDerivAt (boxMapA a t c) (dS a t) Z := by
    have := ((dS a t).hasFDerivAt (x := Z)).const_add c
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [boxMapA, dS]
  have g11 := ((hasFDerivAt_gamZ hψ (ei 1) (ei 1)).comp Z hz).const_mul (-(1 / (2 * a)))
  have g22 := ((hasFDerivAt_gamZ hψ (ei 2) (ei 2)).comp Z hz).const_mul (-(1 / (2 * a)))
  have g12 := ((((hasFDerivAt_gamZ hψ (ei 1) (ei 2)).comp Z hz).add
    ((hasFDerivAt_gamZ hψ (ei 2) (ei 1)).comp Z hz))).const_mul (-(1 / (4 * a)))
  have h := (((g11.smul_const (frozenV'' 1 0 0 Δ)).add (g22.smul_const (frozenV'' 0 1 0 Δ))).add
    (g12.smul_const (frozenV'' 0 0 1 Δ))).const_add (ContinuousLinearMap.id ℝ E3)
  have hfun : (fun Z => frozenV' (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) Δ) = fun Z => ContinuousLinearMap.id ℝ E3 +
        ((-(1 / (2 * a)) * gamZ ψ (ei 1) (ei 1) (boxMapA a t c Z)) • frozenV'' 1 0 0 Δ +
        (-(1 / (2 * a)) * gamZ ψ (ei 2) (ei 2) (boxMapA a t c Z)) • frozenV'' 0 1 0 Δ +
        (-(1 / (4 * a)) * (gamZ ψ (ei 1) (ei 2) (boxMapA a t c Z) +
          gamZ ψ (ei 2) (ei 1) (boxMapA a t c Z))) • frozenV'' 0 0 1 Δ) := by
    funext Z; rw [frozenV'_own_eq]; rfl
  rw [hfun]
  refine h.congr_fderiv ?_
  simp only [frozenVZΔ, A₁', A₂', B', ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.add_comp]

/-- **The frozen Jacobian's `Z`-derivative is `O(t ‖Δ‖)`.** -/
theorem norm_frozenVZΔ_apply_le {ψ : E3 × E3 → E3} {z : E3} {a t M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hM₃ : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃) (Δ h k : E3) :
    ‖frozenVZΔ ψ z a t Δ h k‖ ≤ 4 * (M₃ / a) * t * ‖Δ‖ * ‖h‖ * ‖k‖ := by
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans hM₃
  set H := diagLin (boxScaleA a t) h
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le (abs_boxScaleA_le ha ht hat) h
  have he : ∀ i : Fin 3, ‖ei i‖ = 1 := fun i => by simp [ei]
  have hg : ∀ u v, |gamZ' ψ u v z H| ≤ M₃ * (t * ‖h‖) * ‖u‖ * ‖v‖ := fun u v =>
    (abs_gamZ'_apply_le hM₃ u v H).trans (by gcongr)
  have hdS : ∀ (L : E3 →L[ℝ] ℝ), L.comp (dS a t) h = L H := fun L => rfl
  have ha1 : |A₁' ψ z a t h| ≤ 1 / (2 * a) * (M₃ * (t * ‖h‖)) := by
    rw [A₁', hdS, smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a))]
    gcongr; simpa [he] using hg (ei 1) (ei 1)
  have ha2 : |A₂' ψ z a t h| ≤ 1 / (2 * a) * (M₃ * (t * ‖h‖)) := by
    rw [A₂', hdS, smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a))]
    gcongr; simpa [he] using hg (ei 2) (ei 2)
  have hb : |B' ψ z a t h| ≤ 1 / (4 * a) * (2 * (M₃ * (t * ‖h‖))) := by
    rw [B', hdS, smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * a)), add_apply]
    gcongr
    refine (abs_add_le _ _).trans ?_
    have h1 := hg (ei 1) (ei 2); have h2 := hg (ei 2) (ei 1)
    simp only [he, mul_one] at h1 h2
    linarith
  rw [frozenVZΔ_apply, norm_neg, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  have hP := abs_bendPol_le (A₁' ψ z a t h) (A₂' ψ z a t h) (B' ψ z a t h) Δ k
  have hsum : |A₁' ψ z a t h| + 2 * |B' ψ z a t h| + |A₂' ψ z a t h| ≤
      2 * (M₃ / a * t * ‖h‖) := by
    have e1 : 1 / (2 * a) * (M₃ * (t * ‖h‖)) = (1 / 2) * (M₃ / a * t * ‖h‖) := by
      field_simp
    have e2 : 1 / (4 * a) * (2 * (M₃ * (t * ‖h‖))) = (1 / 2) * (M₃ / a * t * ‖h‖) := by
      field_simp; ring
    rw [e1] at ha1 ha2; rw [e2] at hb
    linarith
  calc _ ≤ 2 * (|A₁' ψ z a t h| + 2 * |B' ψ z a t h| + |A₂' ψ z a t h|) * ‖Δ‖ * ‖k‖ := hP
    _ ≤ 2 * (2 * (M₃ / a * t * ‖h‖)) * ‖Δ‖ * ‖k‖ := by gcongr
    _ = _ := by ring

/-- **The `Z`-derivatives of the true and frozen Jacobians differ by `O(t ‖Δ‖)`.** -/
theorem norm_jacZ_sub_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (z, z) (k, k) ((0 : E3), v) = 0)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (h k : E3) :
    ‖boxUZΔ ψ z a t Δ h k - frozenVZΔ ψ z a t Δ h k‖ ≤ 5 * (M₃ / a) * t * ‖Δ‖ * ‖h‖ * ‖k‖ := by
  have h0 : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃ := by
    simpa using hM₃ 0 ⟨le_rfl, zero_le_one⟩
  calc _ ≤ ‖boxUZΔ ψ z a t Δ h k‖ + ‖frozenVZΔ ψ z a t Δ h k‖ := norm_sub_le _ _
    _ ≤ M₃ / a * t * ‖Δ‖ * ‖h‖ * ‖k‖ + 4 * (M₃ / a) * t * ‖Δ‖ * ‖h‖ * ‖k‖ :=
        add_le_add (norm_boxUZΔ_apply_le ha ht hat hG1 hψ hM₃ h k)
          (norm_frozenVZΔ_apply_le ha ht hat h0 Δ h k)
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.LaunchJacDerivZF3D
