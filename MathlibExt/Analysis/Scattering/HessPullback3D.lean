/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# Pull-back invariance of the metric Hessian (tensor rigidity, bend positivity step 1)

For a `C²` map `Φ : ℝ³ → ℝ³` with `DΦ w` injective and a `C¹` symmetric metric field `G`, positive
definite at `Φ w`, the coordinate Christoffel symbols of the pulled-back metric `Φ^* G` transform by
the classical law, and the class's `G`-Hessian `hessG` is invariant:
`Hess_{Φ^* G} (f ∘ Φ) (w)(u, v) = Hess_G f (Φ w)(DΦ u, DΦ v)`.

## Main results

* `koszul_eq`: the Koszul form of `G` is `G(Γ^G(X, Y), Z)` (trilinear expansion in the `e`-basis).
* `chr_pull_frame` (**the transformation law**):
  `Σ_m Γ(Φ^*G)^m_{ab}(w) DΦ e_m = D²Φ(e_a, e_b) + Γ^G(DΦ e_a, DΦ e_b)`.
* `hessG_pull` (**the invariance**), and `hessG_pullMetric` for the polar cap chart `Ψ`.

No mathematical novelty is claimed: this is the transformation law of the Levi-Civita connection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HessPullback3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D chr chrL dg gmat e e_apply
  sum_gmat_chr pullMetric Ψ s₀ contDiff_Ψ fderiv_Ψ_injective)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)

/-! ## Basis expansions -/

lemma sum_e (X : E3) : ∑ i, X i • e i = X := by
  ext k
  simp [e, Finset.sum_apply, Pi.single_apply]

lemma sum_e_apply (v : Fin 3 → ℝ) (k : Fin 3) : (∑ i, v i • e i : E3) k = v k := by
  simp [e, Finset.sum_apply, Pi.single_apply]

lemma lin_expand (T : E3 →L[ℝ] ℝ) (X : E3) : T X = ∑ i, X i * T (e i) := by
  conv_lhs => rw [← sum_e X]
  simp [map_sum, map_smul]

lemma bilin_expand (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (X Y : E3) :
    B X Y = ∑ i, ∑ j, X i * Y j * B (e i) (e j) := by
  conv_lhs => rw [← sum_e X, ← sum_e Y]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma trilin_expand (T : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (X Y Z : E3) :
    T X Y Z = ∑ i, ∑ j, ∑ k, X i * Y j * Z k * T (e i) (e j) (e k) := by
  conv_lhs => rw [← sum_e X, ← sum_e Y, ← sum_e Z]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  ring

lemma bilinV_expand (B : E3 →L[ℝ] E3 →L[ℝ] E3) (X Y : E3) :
    B X Y = ∑ i, ∑ j, (X i * Y j) • B (e i) (e j) := by
  conv_lhs => rw [← sum_e X, ← sum_e Y]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

lemma linV_expand (P : E3 →L[ℝ] E3) (X : E3) : P X = ∑ i, X i • P (e i) := by
  conv_lhs => rw [← sum_e X]
  simp [map_sum, map_smul]

lemma apply_linV (P : E3 →L[ℝ] E3) (X : E3) (k : Fin 3) : P X k = ∑ i, X i * P (e i) k := by
  conv_lhs => rw [linV_expand P X]
  simp [Finset.sum_apply]

/-! ## The pull-back, the Christoffel vector, nondegeneracy -/

/-- The pull-back `(Φ^* G)_w(a, b) = G_{Φ w}(DΦ a, DΦ b)` (as `pullMetric` for `Φ = Ψ`). -/
def pull (Φ : E3 → E3) (G : Form3D) : Form3D := fun w =>
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip (fderiv ℝ Φ w)).comp ((G (Φ w)).comp (fderiv ℝ Φ w))

@[simp] lemma pull_apply (Φ : E3 → E3) (G : Form3D) (w a b : E3) :
    pull Φ G w a b = G (Φ w) (fderiv ℝ Φ w a) (fderiv ℝ Φ w b) := rfl

lemma pullMetric_eq_pull (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (G : Form3D) :
    pullMetric O r d η G = pull (Ψ O r d η) G := rfl

/-- The Christoffel vector `Γ^G(X, Y) = Σ_m (Σ_{a,b} Γ^m_{ab} X^a Y^b) e_m`. -/
def gammaV (G : Form3D) (z X Y : E3) : E3 := ∑ m, (∑ a, ∑ b, chr G z m a b * X a * Y b) • e m

lemma gammaV_apply (G : Form3D) (z X Y : E3) (m : Fin 3) :
    gammaV G z X Y m = ∑ a, ∑ b, chr G z m a b * X a * Y b := by
  simp only [gammaV]
  exact sum_e_apply (fun m => ∑ a, ∑ b, chr G z m a b * X a * Y b) m

/-- A form positive definite at `w` has an invertible Gram matrix at `w`. -/
lemma isUnit_det_gmat_at (g : Form3D) (w : E3) (hpos : ∀ a, a ≠ 0 → 0 < g w a a) :
    IsUnit (gmat g w).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  change Matrix.mulVec (gmat g w) v = 0 at hMv
  let a : E3 := ∑ i, v i • e i
  have ha : a ≠ 0 := by
    intro ha; apply hv; funext i
    have := congrArg (fun a : E3 => a i) ha
    simpa [a, sum_e_apply] using this
  have hga : g w a a = 0 := by
    have : g w a a = ∑ i, v i * Matrix.mulVec (gmat g w) v i := by
      rw [bilin_expand]
      simp only [a, sum_e_apply, Matrix.mulVec, dotProduct, gmat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, hMv]; simp
  exact (hpos a ha).ne' hga

/-- **The Koszul form of `G` is `G(Γ^G(X, Y), Z)`.** -/
theorem koszul_eq {G : Form3D} (hsym : ∀ z a b, G z a b = G z b a) {z : E3}
    (hdet : IsUnit (gmat G z).det) (X Y Z : E3) :
    (fderiv ℝ G z X Z Y + fderiv ℝ G z Y Z X - fderiv ℝ G z Z X Y) / 2 =
      G z (gammaV G z X Y) Z := by
  have hR : G z (gammaV G z X Y) Z =
      ∑ a, ∑ b, ∑ l, X a * Y b * Z l * ∑ m, gmat G z m l * chr G z m a b := by
    rw [bilin_expand]
    simp only [gammaV_apply, gmat, Matrix.of_apply, Fin.sum_univ_three]
    ring
  rw [hR]
  simp only [sum_gmat_chr hsym hdet]
  rw [trilin_expand (fderiv ℝ G z) X Z Y, trilin_expand (fderiv ℝ G z) Y Z X,
    trilin_expand (fderiv ℝ G z) Z X Y]
  simp only [chrL, dg, Fin.sum_univ_three]
  ring

/-! ## The transformation law -/

variable {Φ : E3 → E3} {G : Form3D}

lemma contDiff_pull (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (pull Φ G) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) (by norm_num)
  exact ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip.contDiff.comp hD).clm_comp
    ((hG.comp (hΦ.of_le (by norm_num))).clm_comp hD)

/-- `∂_c [G(Φ)(DΦ a, DΦ b)]`, by the chain and product rules. -/
theorem fderiv_pull_apply' (hΦ : ContDiff ℝ 2 Φ) {w : E3} (hG : DifferentiableAt ℝ G (Φ w))
    (a b c : E3) :
    fderiv ℝ (fun z => G (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b)) w c =
      fderiv ℝ G (Φ w) (fderiv ℝ Φ w c) (fderiv ℝ Φ w a) (fderiv ℝ Φ w b) +
      G (Φ w) (fderiv ℝ (fderiv ℝ Φ) w c a) (fderiv ℝ Φ w b) +
      G (Φ w) (fderiv ℝ Φ w a) (fderiv ℝ (fderiv ℝ Φ) w c b) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) w :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) w
  have hΦw : HasFDerivAt Φ (fderiv ℝ Φ w) w :=
    (hΦ.differentiable (by norm_num) w).hasFDerivAt
  have hL : HasFDerivAt (fun z => G (Φ z)) ((fderiv ℝ G (Φ w)).comp (fderiv ℝ Φ w)) w :=
    hG.hasFDerivAt.comp w hΦw
  have hu := hD.hasFDerivAt.clm_apply (hasFDerivAt_const a w)
  have hv := hD.hasFDerivAt.clm_apply (hasFDerivAt_const b w)
  have h2 := (hL.clm_apply hu).clm_apply hv
  rw [h2.fderiv]
  simp
  ring

/-- `∂_k (Φ^* G)(e_i, e_l)`. -/
lemma dg_pull (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 1 G) (w : E3) (k i l : Fin 3) :
    dg (pull Φ G) w k i l =
      fderiv ℝ G (Φ w) (fderiv ℝ Φ w (e k)) (fderiv ℝ Φ w (e i)) (fderiv ℝ Φ w (e l)) +
      G (Φ w) (fderiv ℝ (fderiv ℝ Φ) w (e k) (e i)) (fderiv ℝ Φ w (e l)) +
      G (Φ w) (fderiv ℝ Φ w (e i)) (fderiv ℝ (fderiv ℝ Φ) w (e k) (e l)) := by
  have hP : DifferentiableAt ℝ (pull Φ G) w :=
    (contDiff_pull hΦ hG).differentiable one_ne_zero w
  rw [dg, ← PolarCapScatChart3D.fderiv_apply_apply hP]
  exact fderiv_pull_apply' hΦ ((hG.differentiable one_ne_zero) _) _ _ _

/-- **The transformation law of the Christoffel symbols** under `Φ`:
`Σ_m Γ(Φ^*G)^m_{ab}(w) DΦ e_m = D²Φ(e_a, e_b) + Γ^G(DΦ e_a, DΦ e_b)`. -/
theorem chr_pull_frame (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 1 G)
    (hsym : ∀ z a b, G z a b = G z b a) {w : E3}
    (hGpos : ∀ a, a ≠ 0 → 0 < G (Φ w) a a) (hinj : ∀ a, fderiv ℝ Φ w a = 0 → a = 0)
    (a b : Fin 3) :
    ∑ m, chr (pull Φ G) w m a b • fderiv ℝ Φ w (e m) =
      fderiv ℝ (fderiv ℝ Φ) w (e a) (e b) +
        gammaV G (Φ w) (fderiv ℝ Φ w (e a)) (fderiv ℝ Φ w (e b)) := by
  set P := fderiv ℝ Φ w
  set D2 := fderiv ℝ (fderiv ℝ Φ) w
  set z := Φ w
  have hsymP : ∀ y x x', pull Φ G y x x' = pull Φ G y x' x := fun y x x' => by
    simp only [pull_apply]; exact hsym _ _ _
  have hdetP := isUnit_det_gmat_at (pull Φ G) w fun x hx => hGpos _ fun h => hx (hinj x h)
  have hdetG := isUnit_det_gmat_at G z hGpos
  have hD2 : ∀ x y, D2 x y = D2 y x := fun x y =>
    (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  -- the first-kind symbols of the pull
  have hchrL : ∀ j, chrL (pull Φ G) w j a b =
      G z (D2 (e a) (e b)) (P (e j)) + G z (gammaV G z (P (e a)) (P (e b))) (P (e j)) := by
    intro j
    rw [← koszul_eq hsym hdetG]
    simp only [chrL, dg_pull hΦ hG]
    rw [hD2 (e a) (e j), hD2 (e b) (e a), hD2 (e b) (e j), hsym z (P (e j)) (D2 (e a) (e b)),
      hsym z (D2 (e j) (e b)) (P (e a))]
    ring
  set V := ∑ m, chr (pull Φ G) w m a b • P (e m) - (D2 (e a) (e b) + gammaV G z (P (e a)) (P (e b)))
  have hVj : ∀ j, G z V (P (e j)) = 0 := by
    intro j
    have h1 : G z (∑ m, chr (pull Φ G) w m a b • P (e m)) (P (e j)) = chrL (pull Φ G) w j a b := by
      rw [← sum_gmat_chr hsymP hdetP j a b]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gmat, Matrix.of_apply,
        pull_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp only [V, map_sub, map_add, sub_apply, add_apply, h1,
      hchrL j]
    ring
  have hVy : ∀ y, G z V (P y) = 0 := by
    intro y
    rw [linV_expand P y, map_sum]
    simp [hVj]
  have hsurj : Function.Surjective P := by
    have hi : Function.Injective (P : E3 →ₗ[ℝ] E3) := by
      intro x x' hxx
      have := hinj (x - x') (by simpa [map_sub, sub_eq_zero] using hxx)
      exact sub_eq_zero.1 this
    exact LinearMap.injective_iff_surjective.1 hi
  obtain ⟨y, hy⟩ := hsurj V
  have hV0 : V = 0 := by
    by_contra hne
    have := hGpos V hne
    rw [← hy] at this
    rw [hy] at this
    have h0 := hVy y
    rw [hy] at h0
    linarith
  exact sub_eq_zero.1 hV0

/-! ## Invariance of the `G`-Hessian -/

/-- `Γ^G` is bilinear, here through a linear map `P`. -/
lemma gammaV_lin (G : Form3D) (z : E3) (P : E3 →L[ℝ] E3) (u v : E3) :
    gammaV G z (P u) (P v) = ∑ a, ∑ b, (u a * v b) • gammaV G z (P (e a)) (P (e b)) := by
  ext k
  simp only [gammaV_apply, apply_linV P u, apply_linV P v, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [Fin.sum_univ_three]
  ring

/-- **Pull-back invariance of the `G`-Hessian**:
`Hess_{Φ^* G} (f ∘ Φ)(w)(u, v) = Hess_G f (Φ w)(DΦ u, DΦ v)`. -/
theorem hessG_pull (hΦ : ContDiff ℝ 2 Φ) (hG : ContDiff ℝ 1 G)
    (hsym : ∀ z a b, G z a b = G z b a) {w : E3}
    (hGpos : ∀ a, a ≠ 0 → 0 < G (Φ w) a a) (hinj : ∀ a, fderiv ℝ Φ w a = 0 → a = 0)
    {f : E3 → ℝ} (hf : ContDiffAt ℝ 2 f (Φ w)) (u v : E3) :
    hessG (pull Φ G) (f ∘ Φ) w u v = hessG G f (Φ w) (fderiv ℝ Φ w u) (fderiv ℝ Φ w v) := by
  set P := fderiv ℝ Φ w
  set D2 := fderiv ℝ (fderiv ℝ Φ) w
  set z := Φ w
  set L := fderiv ℝ f z
  have hΦd : ∀ y, DifferentiableAt ℝ Φ y := fun y => hΦ.differentiable (by norm_num) y
  have hfz : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ Φ) w :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) w
  have hD2 : ∀ x y, D2 x y = D2 y x := fun x y =>
    (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) x y
  -- the chain rule near `w`
  have hev : (fun y => fderiv ℝ (f ∘ Φ) y u) =ᶠ[nhds w]
      fun y => fderiv ℝ f (Φ y) (fderiv ℝ Φ y u) := by
    have h1 : ∀ᶠ x in nhds z, ContDiffAt ℝ 2 f x := hf.eventually (by simp)
    have h2 : ∀ᶠ y in nhds w, ContDiffAt ℝ 2 f (Φ y) :=
      (hΦd w).continuousAt.tendsto.eventually h1
    filter_upwards [h2] with y hy
    rw [fderiv_comp y (hy.differentiableAt (by norm_num)) (hΦd y)]
    rfl
  have hfirst : fderiv ℝ (fun y => fderiv ℝ (f ∘ Φ) y u) w v =
      fderiv ℝ (fderiv ℝ f) z (P v) (P u) + L (D2 v u) := by
    rw [hev.fderiv_eq]
    have hA : HasFDerivAt (fun y => fderiv ℝ f (Φ y)) ((fderiv ℝ (fderiv ℝ f) z).comp P) w :=
      hDf.hasFDerivAt.comp w (hΦd w).hasFDerivAt
    have hB := hD.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
    rw [(hA.clm_apply hB).fderiv]
    simp [P, D2, L, z]
    ring
  have hfirst' : fderiv ℝ (fun y => fderiv ℝ f y (P u)) z (P v) =
      fderiv ℝ (fderiv ℝ f) z (P v) (P u) := by
    rw [fderiv_clm_apply hDf (differentiableAt_const _)]
    simp
  have hcomp : fderiv ℝ (f ∘ Φ) w = L.comp P := fderiv_comp w hfz (hΦd w)
  -- the Christoffel terms
  have hvec : ∑ m, (∑ a, ∑ b, chr (pull Φ G) w m a b * u a * v b) • P (e m) =
      D2 u v + gammaV G z (P u) (P v) := by
    have hsplit : ∑ m, (∑ a, ∑ b, chr (pull Φ G) w m a b * u a * v b) • P (e m) =
        ∑ a, ∑ b, (u a * v b) • ∑ m, chr (pull Φ G) w m a b • P (e m) := by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
      congr 1; ring
    rw [hsplit, bilinV_expand D2 u v, gammaV_lin G z P u v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [chr_pull_frame hΦ hG hsym hGpos hinj a b, smul_add]
  have hL1 : ∑ m, (∑ a, ∑ b, chr (pull Φ G) w m a b * u a * v b) * fderiv ℝ (f ∘ Φ) w (e m) =
      L (D2 u v) + L (gammaV G z (P u) (P v)) := by
    rw [← map_add, ← hvec, hcomp, map_sum]
    simp [map_smul]
  have hL2 : ∑ m, (∑ a, ∑ b, chr G z m a b * P u a * P v b) * L (e m) =
      L (gammaV G z (P u) (P v)) := by
    simp [gammaV, map_sum, map_smul]
  simp only [hessG]
  rw [hfirst, hfirst', hL1]
  change _ = _ - ∑ m, (∑ a, ∑ b, chr G z m a b * P u a * P v b) * L (e m)
  rw [hL2, hD2 v u]
  ring

/-- **The polar cap chart instance**: `Hess_{Ψ^* G} (f ∘ Ψ) = Hess_G f (Ψ ·)(DΨ ·, DΨ ·)`. -/
theorem hessG_pullMetric {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} (hs : 0 < s₀ r d η)
    (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G) {w : E3} {f : E3 → ℝ}
    (hf : ContDiffAt ℝ 2 f (Ψ O r d η w)) (u v : E3) :
    hessG (pullMetric O r d η G) (f ∘ Ψ O r d η) w u v =
      hessG G f (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w u) (fderiv ℝ (Ψ O r d η) w v) := by
  rw [pullMetric_eq_pull]
  refine hessG_pull contDiff_Ψ (hG.smooth.of_le (by norm_num)) hG.symm (fun a ha => ?_)
    (fun a ha => fderiv_Ψ_injective hs w ha) hf u v
  obtain ⟨C, hC, hCa⟩ := hG.coercive (Ψ O r d η w)
  have := hCa a
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  nlinarith [mul_pos hC (mul_pos hn hn)]

end MathlibExt.Analysis.Scattering.HessPullback3D
