/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearPseudoLin3D

/-!
# The Stefanov–Uhlmann identity in the variables of Stefanov–Uhlmann–Vasy (W1a)

This file states the pseudo-linearization identity in the cotangent (Hamiltonian) form used by
Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), §7.2, eq. (3)–(4) and eq. `tilde-I-defn`):
the unknown is the difference of the DUAL metrics `f = g⁻¹ - ĝ⁻¹`, and the identity is a weighted
X-ray transform of the `n + 1` tensors
`f₀ = (g ⊗ g) f`, `fⱼ = (g ⊗ g) ∂ⱼ f` (`j = 1, …, n`), or of `uⱼ = e^{-F/x} fⱼ`.

Covectors are elements of the real dual `E3 →L[ℝ] ℝ`; the phase space is `E3 × (E3 →L[ℝ] ℝ)`. A
cometric is given by its raising operator `Gm x : (E3 →L[ℝ] ℝ) →L[ℝ] E3` and the derivative field
`DGm x w = ∂_w Gm(x)`. The Hamiltonian field of `H = ½ ξ(Gm ξ)` is
`(Gm ξ, -½ (w ↦ ξ(∂_w Gm ξ)))`.

## Main results

* `ham_su_defect`: along a bicharacteristic `Z` of the first cometric, the integral of
  `DZ̃(Z s, ℓ - s)(V - Ṽ)(Z s)` is `Z ℓ - Z̃(Z 0, ℓ)` (SUV Lemma `SU-identity`).
* `ham_su_identity`: with cotangent lens data `Z̃(Z 0, ℓ) = Z ℓ` the integral vanishes
  (SUV Proposition `pr1`).
* `suv_identity_f`: its momentum component, written with the weights `suvA` (SUV's `A^j_i`) and
  `suvB` (the corrected `B`, see below) and the tensors `f₀`, `fⱼ` evaluated on the velocity.
* `suv_identity_u`: the same identity in the conjugated variables `uⱼ = e^{-F/x} fⱼ`.
* `suvA_zero`: at `τ = 0` the weight is `-½ eʲ` (the `-½ δ` of SUV Lemma `lemma:A`).

## On SUV's `B`

The momentum component of `(V - Ṽ) = (f ξ, -½ ∂ₓ f ξ·ξ)` contributes `∂Ξ̃/∂x (f ξ)`. SUV write
this term as `Bᵢ f(ξ, ξ)` with `Bᵢ = ∂Ξ̃ᵢ/∂xʲ gʲᵏ ξₖ` (their eq. (4)); that is the conformal
(sound-speed) form and is not correct for tensors, where `f ξ` need not be parallel to `g⁻¹ ξ`. The
correct term, proved here, is `Σ_r f₀(e_r, X') · Bʳ` with `Bʳ = ∂Ξ̃/∂x (g⁻¹ eʳ)`: a once-contracted
transform of `f₀`. The `A`-term is as in SUV.

## What is assumed

* A flow package `FieldFlow W` (global forward flow of a field `W` with its derivative, as in
  `ConformalChordFlow`) whose field is the Hamiltonian field of `Gm₂` at the points of the
  bicharacteristic (`hW`). `LegendreHamFlow3D` builds one from #1721's tangent flow package.
* Lens data in cotangent form. It follows from tangent lens data when the two metrics agree as
  tensors at the two end points (the Legendre maps agree there).
* For `suv_identity_f`: the first metric `g₁` is symmetric and inverse to `Gm₁` at the points of
  the bicharacteristic.

## References

No mathematical novelty is claimed.
* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (su_identity)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)

noncomputable section

namespace MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D

/-- Covectors on `E3`. -/
abbrev Cov3 := E3 →L[ℝ] ℝ

/-- The cotangent phase space `T*E3 = E3 × E3*`. -/
abbrev Phase3 := E3 × Cov3

/-- A cometric field, given by its raising operator `ξ ↦ g⁻¹ ξ`. -/
abbrev CoMetric3D := E3 → Cov3 →L[ℝ] E3

/-- A derivative field for a cometric: `DGm x w = ∂_w Gm(x)`. -/
abbrev CoDeriv3D := E3 → E3 →L[ℝ] Cov3 →L[ℝ] E3

/-- The `j`-th coordinate vector of `E3`. -/
def e (j : Fin 3) : E3 := EuclideanSpace.single j 1

/-- The `j`-th coordinate covector of `E3` (dual basis of `e`). -/
def eDual (j : Fin 3) : Cov3 := EuclideanSpace.proj j

lemma eDual_e (i j : Fin 3) : eDual i (e j) = if j = i then 1 else 0 := by
  simp [eDual, e, eq_comm]

/-- Every covector is `Σⱼ c(eⱼ) eʲ`. -/
lemma cov_eq_sum (c : Cov3) : c = ∑ j, c (e j) • eDual j := by
  ext w
  have hw : w = ∑ j, w j • e j := by
    ext k
    simp [e, Pi.single_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hw]
  simp [eDual, map_sum, map_smul, mul_comm]

/-- The covector `w ↦ ξ(DGm x w ξ) = ∂_w (ξ(Gm ξ))`. -/
def quadDeriv (DGm : CoDeriv3D) (x : E3) (ξ : Cov3) : Cov3 :=
  ξ.comp ((ContinuousLinearMap.apply ℝ E3 ξ).comp (DGm x))

@[simp] lemma quadDeriv_apply (DGm : CoDeriv3D) (x : E3) (ξ : Cov3) (w : E3) :
    quadDeriv DGm x ξ w = ξ (DGm x w ξ) := rfl

/-- The Hamiltonian field of `H(x, ξ) = ½ ξ(Gm(x) ξ)` (SUV eq. `HV`). -/
def hamField (Gm : CoMetric3D) (DGm : CoDeriv3D) (p : Phase3) : Phase3 :=
  (Gm p.1 p.2, -(1 / 2 : ℝ) • quadDeriv DGm p.1 p.2)

/-- `Z` is a bicharacteristic of the cometric on `[0, ℓ]`. -/
structure IsBichar (Gm : CoMetric3D) (DGm : CoDeriv3D) (Z : ℝ → Phase3) (ℓ : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  hasDeriv : ∀ s ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt Z (hamField Gm DGm (Z s)) (Icc 0 ℓ) s

/-- A global forward flow of a field `W` on phase space with its derivative, in the form used by
`su_identity` (compare `ConformalChordFlow`). The identities below need `W` to be the Hamiltonian
field of `Gm₂` only at the points of the bicharacteristic, which is what a Legendre conjugate of a
cut-off geodesic spray gives (`LegendreHamFlow3D`). -/
structure FieldFlow (W : Phase3 → Phase3) where
  Φ : Phase3 → ℝ → Phase3
  DΦ : Phase3 → ℝ → Phase3 →L[ℝ] Phase3
  cont_V : Continuous W
  cont_Φ : ContinuousOn (fun q : Phase3 × ℝ => Φ q.1 q.2) (univ ×ˢ Ici 0)
  cont_D : ContinuousOn (fun q : Phase3 × ℝ => DΦ q.1 q.2) (univ ×ˢ Ici 0)
  hasFDeriv : ∀ p, ∀ τ > 0, HasFDerivAt (fun q : Phase3 × ℝ => Φ q.1 q.2)
    ((DΦ p τ).comp (ContinuousLinearMap.fst ℝ Phase3 ℝ) +
      (ContinuousLinearMap.snd ℝ Phase3 ℝ).smulRight (W (Φ p τ))) (p, τ)
  transport : ∀ p, ∀ τ > 0, DΦ p τ (W p) = W (Φ p τ)
  init : ∀ p, Φ p 0 = p
  D_zero : ∀ p, DΦ p 0 = ContinuousLinearMap.id ℝ Phase3

/-- A global flow of the Hamiltonian field of `Gm` itself. -/
abbrev HamFlow (Gm : CoMetric3D) (DGm : CoDeriv3D) := FieldFlow (hamField Gm DGm)

variable {Gm₁ Gm₂ : CoMetric3D} {DGm₁ DGm₂ : CoDeriv3D} {W : Phase3 → Phase3}

/-- The integrand of the Hamiltonian identity. -/
def hamIntegrand (Gm₁ : CoMetric3D) (DGm₁ : CoDeriv3D) (F : FieldFlow W)
    (Z : ℝ → Phase3) (ℓ s : ℝ) : Phase3 :=
  F.DΦ (Z s) (ℓ - s) (hamField Gm₁ DGm₁ (Z s) - W (Z s))

lemma continuousOn_hamIntegrand (F : FieldFlow W) {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁)) :
    ContinuousOn (hamIntegrand Gm₁ DGm₁ F Z ℓ) (Icc 0 ℓ) := by
  have hcZ : ContinuousOn Z (Icc 0 ℓ) := fun s hs => (hZ.hasDeriv s hs).continuousWithinAt
  have hmaps : MapsTo (fun s => (Z s, ℓ - s)) (Icc 0 ℓ) (univ ×ˢ Ici 0) :=
    fun s hs => ⟨trivial, show (0 : ℝ) ≤ ℓ - s by linarith [hs.2]⟩
  have hD : ContinuousOn (fun s => F.DΦ (Z s) (ℓ - s)) (Icc 0 ℓ) :=
    F.cont_D.comp (hcZ.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
  exact hD.clm_apply ((hV₁.comp_continuousOn hcZ).sub (F.cont_V.comp_continuousOn hcZ))

/-- **SU identity without lens data** (SUV Lemma `SU-identity`, cotangent form). -/
theorem ham_su_defect (F : FieldFlow W) {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁)) :
    ∫ s in (0 : ℝ)..ℓ, hamIntegrand Gm₁ DGm₁ F Z ℓ s = Z ℓ - F.Φ (Z 0) ℓ := by
  have hcZ : ContinuousOn Z (Icc 0 ℓ) := fun s hs => (hZ.hasDeriv s hs).continuousWithinAt
  have hmaps : MapsTo (fun s => (Z s, ℓ - s)) (Icc 0 ℓ) (univ ×ˢ Ici 0) :=
    fun s hs => ⟨trivial, show (0 : ℝ) ≤ ℓ - s by linarith [hs.2]⟩
  have hFc : ContinuousOn (fun s => F.Φ (Z s) (ℓ - s)) (Icc 0 ℓ) :=
    F.cont_Φ.comp (hcZ.prodMk (continuousOn_const.sub continuousOn_id)) hmaps
  have h := su_identity (Φ₁ := fun _ s => Z s) (z := Z 0) hZ.nonneg rfl hZ.hasDeriv
    (fun s hs => F.hasFDeriv _ _ (by linarith [hs.2]))
    (fun s hs => F.transport _ _ (by linarith [hs.2])) (F.init _) hFc
    (continuousOn_hamIntegrand F hZ hV₁)
  exact h.symm

/-- **SU identity with lens data** (SUV Proposition `pr1`). -/
theorem ham_su_identity (F : FieldFlow W) {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hlens : F.Φ (Z 0) ℓ = Z ℓ) :
    ∫ s in (0 : ℝ)..ℓ, hamIntegrand Gm₁ DGm₁ F Z ℓ s = 0 := by
  rw [ham_su_defect F hZ hV₁, hlens, sub_self]

/-! ## The weights and the tensors of SUV -/

/-- SUV's weight `A^j_i(z) = -½ ∂Ξ̃ᵢ/∂ξⱼ(τ, z)`, as a covector in `i`, at flow time `τ`
(SUV eq. (4) with `τ` the exit time). -/
def suvA (F : FieldFlow W) (j : Fin 3) (z : Phase3) (τ : ℝ) : Cov3 :=
  -(1 / 2 : ℝ) • (F.DΦ z τ (0, eDual j)).2

/-- The corrected `B`-weight `Bʳ(z) = ∂Ξ̃/∂x (g⁻¹ eʳ)` at flow time `τ`. -/
def suvB (Gm₁ : CoMetric3D) (F : FieldFlow W) (r : Fin 3) (z : Phase3) (τ : ℝ) : Cov3 :=
  (F.DΦ z τ (Gm₁ z.1 (eDual r), 0)).2

/-- The cometric difference `f = Gm₁ - Gm₂` lowered by `g₁` on both sides: `f₀ = (g₁ ⊗ g₁) f`. -/
def f₀ (g₁ : Form3D) (Gm₁ Gm₂ : CoMetric3D) (x v w : E3) : ℝ :=
  g₁ x v ((Gm₁ x - Gm₂ x) (g₁ x w))

/-- `fⱼ = (g₁ ⊗ g₁) ∂ⱼ f`. -/
def fD (g₁ : Form3D) (DGm₁ DGm₂ : CoDeriv3D) (j : Fin 3) (x v w : E3) : ℝ :=
  g₁ x v ((DGm₁ x (e j) - DGm₂ x (e j)) (g₁ x w))

/-- The full `f`-form integrand of `J f` along `Z` (SUV `tilde-I-defn`, corrected `B`). -/
def suvJIntegrand (g₁ : Form3D) (Gm₁ : CoMetric3D) (DGm₁ : CoDeriv3D) (Gm₂ : CoMetric3D)
    (DGm₂ : CoDeriv3D) (F : FieldFlow W) (Z : ℝ → Phase3) (ℓ s : ℝ) : Cov3 :=
  (∑ j, fD g₁ DGm₁ DGm₂ j (Z s).1 (Gm₁ (Z s).1 (Z s).2) (Gm₁ (Z s).1 (Z s).2) •
      suvA F j (Z s) (ℓ - s)) +
    ∑ r, f₀ g₁ Gm₁ Gm₂ (Z s).1 (e r) (Gm₁ (Z s).1 (Z s).2) • suvB Gm₁ F r (Z s) (ℓ - s)

/-- Pointwise: the momentum part of the SU integrand is the `f`-form integrand. -/
lemma snd_hamIntegrand (g₁ : Form3D) (F : FieldFlow W) (Z : ℝ → Phase3) (ℓ s : ℝ)
    (hW : W (Z s) = hamField Gm₂ DGm₂ (Z s))
    (hinv : ∀ ξ : Cov3, g₁ (Z s).1 (Gm₁ (Z s).1 ξ) = ξ)
    (hinv' : ∀ v : E3, Gm₁ (Z s).1 (g₁ (Z s).1 v) = v)
    (hsymm : ∀ v w : E3, g₁ (Z s).1 v w = g₁ (Z s).1 w v) :
    (hamIntegrand Gm₁ DGm₁ F Z ℓ s).2 = suvJIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F Z ℓ s := by
  set x := (Z s).1
  set ξ := (Z s).2
  set D := F.DΦ (Z s) (ℓ - s)
  -- the two parts of `V₁ - V₂`
  have hsplit : hamField Gm₁ DGm₁ (Z s) - hamField Gm₂ DGm₂ (Z s) =
      ((Gm₁ x - Gm₂ x) ξ, 0) + (0, -(1 / 2 : ℝ) • (quadDeriv DGm₁ x ξ - quadDeriv DGm₂ x ξ)) := by
    simp only [hamField, Prod.mk_sub_mk, Prod.mk_add_mk, add_zero, zero_add,
      sub_apply, smul_sub, x, ξ]
  -- momentum covector as a sum over the dual basis
  have hmom : (0, -(1 / 2 : ℝ) • (quadDeriv DGm₁ x ξ - quadDeriv DGm₂ x ξ)) =
      ∑ j, (fD g₁ DGm₁ DGm₂ j x (Gm₁ x ξ) (Gm₁ x ξ) * -(1 / 2 : ℝ)) • ((0 : E3), eDual j) := by
    rw [cov_eq_sum (-(1 / 2 : ℝ) • (quadDeriv DGm₁ x ξ - quadDeriv DGm₂ x ξ))]
    rw [Prod.ext_iff]
    refine ⟨by simp [Prod.fst_sum], ?_⟩
    simp only [Prod.snd_sum, Prod.smul_snd]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [fD, hinv, smul_apply, sub_apply, quadDeriv_apply, smul_eq_mul, map_sub]
    ring
  -- position vector `f ξ = Gm₁ (Σ_r f₀(e_r, X') eʳ)`
  have hpos : ((Gm₁ x - Gm₂ x) ξ, (0 : Cov3)) =
      ∑ r, f₀ g₁ Gm₁ Gm₂ x (e r) (Gm₁ x ξ) • (Gm₁ x (eDual r), (0 : Cov3)) := by
    have hc : g₁ x ((Gm₁ x - Gm₂ x) ξ) =
        ∑ r, f₀ g₁ Gm₁ Gm₂ x (e r) (Gm₁ x ξ) • eDual r := by
      rw [cov_eq_sum (g₁ x ((Gm₁ x - Gm₂ x) ξ))]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [f₀, hinv]
      rw [hsymm]
    have hv : (Gm₁ x - Gm₂ x) ξ = ∑ r, f₀ g₁ Gm₁ Gm₂ x (e r) (Gm₁ x ξ) • Gm₁ x (eDual r) := by
      rw [← hinv' ((Gm₁ x - Gm₂ x) ξ), hc, map_sum]
      simp [map_smul]
    rw [Prod.ext_iff]
    refine ⟨?_, by simp [Prod.snd_sum]⟩
    rw [hv]
    simp [Prod.fst_sum]
  unfold hamIntegrand suvJIntegrand
  rw [hW, hsplit, map_add, hpos, hmom, map_sum, map_sum, Prod.snd_add, Prod.snd_sum, Prod.snd_sum,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul, Prod.smul_snd, suvA, smul_smul]
    rfl
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_smul, Prod.smul_snd, suvB]
    rfl

/-- **The SU identity in SUV's tensors (`f`-form).** Along a bicharacteristic `Z = (X, Ξ)` of the
first cometric with cotangent lens data, writing `X' = g⁻¹Ξ` for the velocity,
`∫₀^ℓ (Σⱼ fⱼ(X)(X', X') Aʲ(Z, ℓ - s) + Σ_r f₀(X)(e_r, X') Bʳ(Z, ℓ - s)) ds = 0`. -/
theorem suv_identity_f (g₁ : Form3D) (F : FieldFlow W) {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hlens : F.Φ (Z 0) ℓ = Z ℓ)
    (hW : ∀ s ∈ Icc (0 : ℝ) ℓ, W (Z s) = hamField Gm₂ DGm₂ (Z s))
    (hinv : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ ξ : Cov3, g₁ (Z s).1 (Gm₁ (Z s).1 ξ) = ξ)
    (hinv' : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v : E3, Gm₁ (Z s).1 (g₁ (Z s).1 v) = v)
    (hsymm : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v w : E3, g₁ (Z s).1 v w = g₁ (Z s).1 w v) :
    ∫ s in (0 : ℝ)..ℓ, suvJIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F Z ℓ s = 0 := by
  have hint : IntervalIntegrable (hamIntegrand Gm₁ DGm₁ F Z ℓ) volume 0 ℓ :=
    (continuousOn_hamIntegrand F hZ hV₁).intervalIntegrable_of_Icc hZ.nonneg
  have h := congrArg Prod.snd (ham_su_identity F hZ hV₁ hlens)
  have hc := (ContinuousLinearMap.snd ℝ E3 Cov3).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_snd'] at hc
  rw [← hc, Prod.snd_zero] at h
  rw [← h]
  refine (intervalIntegral.integral_congr fun s hs => ?_).symm
  have hs' : s ∈ Icc (0 : ℝ) ℓ := by rwa [uIcc_of_le hZ.nonneg] at hs
  exact snd_hamIntegrand g₁ F Z ℓ s (hW s hs') (hinv s hs') (hinv' s hs') (hsymm s hs')

/-- `uⱼ = e^{-F/x} fⱼ` (`j ≥ 1`), with `x` a boundary defining function and `F` SUV's digamma. -/
def uD (g₁ : Form3D) (DGm₁ DGm₂ : CoDeriv3D) (bdf : E3 → ℝ) (Fd : ℝ) (j : Fin 3)
    (x v w : E3) : ℝ :=
  Real.exp (-(Fd / bdf x)) * fD g₁ DGm₁ DGm₂ j x v w

/-- `u₀ = e^{-F/x} f₀`. -/
def u₀ (g₁ : Form3D) (Gm₁ Gm₂ : CoMetric3D) (bdf : E3 → ℝ) (Fd : ℝ) (x v w : E3) : ℝ :=
  Real.exp (-(Fd / bdf x)) * f₀ g₁ Gm₁ Gm₂ x v w

/-- The `u`-form integrand: `e^{F/x}(Σⱼ uⱼ(X', X') Aʲ + Σ_r u₀(e_r, X') Bʳ)`. -/
def suvUIntegrand (g₁ : Form3D) (Gm₁ : CoMetric3D) (DGm₁ : CoDeriv3D) (Gm₂ : CoMetric3D)
    (DGm₂ : CoDeriv3D) (F : FieldFlow W) (bdf : E3 → ℝ) (Fd : ℝ) (Z : ℝ → Phase3)
    (ℓ s : ℝ) : Cov3 :=
  Real.exp (Fd / bdf (Z s).1) •
    ((∑ j, uD g₁ DGm₁ DGm₂ bdf Fd j (Z s).1 (Gm₁ (Z s).1 (Z s).2) (Gm₁ (Z s).1 (Z s).2) •
        suvA F j (Z s) (ℓ - s)) +
      ∑ r, u₀ g₁ Gm₁ Gm₂ bdf Fd (Z s).1 (e r) (Gm₁ (Z s).1 (Z s).2) •
        suvB Gm₁ F r (Z s) (ℓ - s))

lemma suvUIntegrand_eq (g₁ : Form3D) (F : FieldFlow W) (bdf : E3 → ℝ) (Fd : ℝ)
    (Z : ℝ → Phase3) (ℓ s : ℝ) :
    suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F bdf Fd Z ℓ s =
      suvJIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F Z ℓ s := by
  have hexp : Real.exp (Fd / bdf (Z s).1) * Real.exp (-(Fd / bdf (Z s).1)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [suvUIntegrand, suvJIntegrand, uD, u₀, smul_add, Finset.smul_sum, smul_smul,
    ← mul_assoc, hexp, one_mul]

/-- **The SU identity in SUV's variables `u₀, u₁, u₂, u₃` (W1a).** With
`uⱼ = e^{-F/x}(g₁ ⊗ g₁)∂ⱼ f`, `u₀ = e^{-F/x}(g₁ ⊗ g₁) f`, `f = g₁⁻¹ - g₂⁻¹`:
`∫₀^ℓ e^{F/x(X)} (Σⱼ Aʲ(Z, ℓ - s) uⱼ(X)(X', X') + Σ_r Bʳ(Z, ℓ - s) u₀(X)(e_r, X')) ds = 0`. -/
theorem suv_identity_u (g₁ : Form3D) (F : FieldFlow W) (bdf : E3 → ℝ) (Fd : ℝ)
    {Z : ℝ → Phase3} {ℓ : ℝ}
    (hZ : IsBichar Gm₁ DGm₁ Z ℓ) (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hlens : F.Φ (Z 0) ℓ = Z ℓ)
    (hW : ∀ s ∈ Icc (0 : ℝ) ℓ, W (Z s) = hamField Gm₂ DGm₂ (Z s))
    (hinv : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ ξ : Cov3, g₁ (Z s).1 (Gm₁ (Z s).1 ξ) = ξ)
    (hinv' : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v : E3, Gm₁ (Z s).1 (g₁ (Z s).1 v) = v)
    (hsymm : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v w : E3, g₁ (Z s).1 v w = g₁ (Z s).1 w v) :
    ∫ s in (0 : ℝ)..ℓ, suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂ F bdf Fd Z ℓ s = 0 := by
  simp only [suvUIntegrand_eq]
  exact suv_identity_f g₁ F hZ hV₁ hlens hW hinv hinv' hsymm

/-- **Weights at exit time zero**: `Aʲ(z, 0) = -½ eʲ`, i.e. `A^j_i = -½ δ^j_i` (the leading term
of SUV Lemma `lemma:A`). -/
theorem suvA_zero (F : FieldFlow W) (j : Fin 3) (z : Phase3) :
    suvA F j z 0 = -(1 / 2 : ℝ) • eDual j := by
  simp [suvA, F.D_zero]

/-- The `i`-th component `A^j_i` of the weight at `τ = 0`. -/
theorem suvA_zero_apply (F : FieldFlow W) (i j : Fin 3) (z : Phase3) :
    suvA F j z 0 (e i) = if i = j then -(1 / 2 : ℝ) else 0 := by
  rw [suvA_zero, smul_apply, eDual_e, smul_eq_mul]
  split_ifs <;> simp_all

/-- At `τ = 0` the corrected `B`-weight is `0` (the flow derivative is the identity, so the
position block does not reach the momentum). -/
theorem suvB_zero (F : FieldFlow W) (r : Fin 3) (z : Phase3) :
    suvB Gm₁ F r z 0 = 0 := by
  simp [suvB, F.D_zero]

/-! ## From geodesics to bicharacteristics (Legendre map) -/

/-- **Geodesics are bicharacteristics.** If `(γ, γ', γ'')` solves the implicit geodesic equation
`g(γ'', w) + K_g(γ', w) = 0` of a symmetric metric `g` with inverse `Gm`, and `DGm` is the
derivative of the inverse (`d(DGm x w c) = -∂_w g(Gm c, Gm d)`), then `(γ, g(γ) γ')` is a
bicharacteristic of `Gm`. This is the input W1c needs to transport lens data to cotangent form. -/
theorem isBichar_of_geodesic {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {Gm : CoMetric3D}
    {DGm : CoDeriv3D} {γ γ' γ'' : ℝ → E3} {Dcur : ℝ → E3 →L[ℝ] E3 →L[ℝ] ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : ∀ s ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt γ (γ' s) (Icc 0 ℓ) s)
    (hγ' : ∀ s ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt γ' (γ'' s) (Icc 0 ℓ) s)
    (hgγ : ∀ s ∈ Icc (0 : ℝ) ℓ, HasDerivWithinAt (fun t => g (γ t)) (Dcur s) (Icc 0 ℓ) s)
    (hDcur : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ a b, Dcur s a b = Dg (γ s) a b (γ' s))
    (hode : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ w, g (γ s) (γ'' s) w + koszulForm Dg (γ s) (γ' s) w = 0)
    (hinv' : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ v : E3, Gm (γ s) (g (γ s) v) = v)
    (hDGm : ∀ s ∈ Icc (0 : ℝ) ℓ, ∀ w (c d : Cov3),
      d (DGm (γ s) w c) = -Dg (γ s) (Gm (γ s) c) (Gm (γ s) d) w) :
    IsBichar Gm DGm (fun s => (γ s, g (γ s) (γ' s))) ℓ := by
  refine ⟨hℓ, fun s hs => ?_⟩
  have h2 := (hgγ s hs).clm_apply (hγ' s hs)
  refine ((hγ s hs).prodMk h2).congr_deriv ?_
  simp only [hamField, hinv' s hs]
  refine Prod.ext rfl ?_
  ext w
  simp only [add_apply, hDcur s hs, smul_apply, quadDeriv_apply, hDGm s hs, hinv' s hs,
    smul_eq_mul]
  have := hode s hs w
  simp only [koszulForm] at this
  linarith

end MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
