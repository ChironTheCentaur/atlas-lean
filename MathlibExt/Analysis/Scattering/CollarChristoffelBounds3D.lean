/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

/-!
# Class-uniform Christoffel bounds `X0`, `X1` (tensor rigidity, collar constants CC1)

The coordinate Christoffel symbols `chr g w m i j` of `g = Ψ^* G` (the polar cap chart's pulled
metric) and their first derivatives are bounded on the chart, with constants that depend only on
the class bounds `B`, `c_G` of the metric (`|G|, |DG|, |D²G| ≤ B`, `G ≥ c_G` on the chart image),
on the ranges of `r`, `d` and on `η₀, X, Y_max`; they hold for every rotation `O`, every
`r ∈ [r₋, r₊]`, `d ∈ [d₋, d₊]`, every height `η ∈ [0, η₀]` and every point with `0 ≤ x ≤ X`,
`|y| ≤ Y_max`.

## Main results

* `abs_fderiv_chr_le`: at one point, for any `C²` coercive `g`, the derivative of `chr` is bounded
  by `3 (27/2 N² M₁² + 3/2 N M₂)` from `|(g⁻¹)ₘₗ| ≤ N`, `|∂_u g(e_a, e_b)| ≤ M₁|u|` and
  `|∂_u ∂_k g(e_a, e_b)| ≤ M₂|u|` (the inverse is differentiated as `-g⁻¹ (∂g) g⁻¹`).
* `abs_fderiv_dg_pull_le`: for `g = Φ^* G`, `M₂ = B (D₁⁴ + 5 D₁² D₂ + 2 D₁ D₃ + 2 D₂²)`.
* `exists_X1_class`: the class-uniform `X1` at the reference height.
* `chr_bounds_class` (`X0` and `X1` at every height `η ≤ η₀`, by the translation `shiftW`):
  what C2 (`H_chr`) takes.

No mathematical novelty is claimed. The chart family is that of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section


noncomputable section

/-- Instance search does not reach the norms on the iterated spaces of continuous linear maps on
its own; these local instances (the standard ones) let it. -/
noncomputable local instance instNACGBilCC :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilCC :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGTriCC :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSTriCC :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNACGVecCC :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

noncomputable local instance instNSVecCC :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) :=
  inferInstance

open Set Real Matrix

namespace MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D
open MathlibExt.Analysis.Scattering.UniformChartConstants3D
open MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

/-! ## The derivative of the Christoffel symbols at one point -/

section Generic

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- The derivative of the inverse Gram matrix: `∂_u (g⁻¹) = -g⁻¹ (∂_u g) g⁻¹`. -/
theorem fderiv_inv_gmat (hg : ContDiff ℝ 1 g) (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (w u : E3)
    (m q : Fin 3) :
    fderiv ℝ (fun z => (gmat g z)⁻¹ m q) w u =
      -((gmat g w)⁻¹ * Matrix.of (fun p s => fderiv ℝ g w u (e p) (e s)) * (gmat g w)⁻¹) m q := by
  set A := gmat g w
  set I := A⁻¹
  have hIc : ∀ p s, ContDiff ℝ 1 fun z => (gmat g z)⁻¹ p s := fun p s =>
    contDiff_matrix_inv_apply (contDiff_gmat_apply hg) (fun z => (isUnit_det_gmat hpos z).ne_zero)
      p s
  have hAc : ∀ p s, ContDiff ℝ 1 fun z => gmat g z p s := fun p s => contDiff_gmat_apply hg p s
  set dI : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p s => fderiv ℝ (fun z => (gmat g z)⁻¹ p s) w u
  set dA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p s => fderiv ℝ g w u (e p) (e s)
  have hdA : ∀ p s, fderiv ℝ (fun z => gmat g z p s) w u = dA p s := fun p s => by
    have hd : DifferentiableAt ℝ g w := (hg.differentiable one_ne_zero) w
    simp only [gmat, Matrix.of_apply, dA]
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  -- differentiate `Σ_s A_ps I_sq = δ_pq`
  have hid : ∀ z, ∀ p q,
      ∑ s, gmat g z p s * (gmat g z)⁻¹ s q = (1 : Matrix (Fin 3) (Fin 3) ℝ) p q :=
    fun z p q => by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_det_gmat hpos z)]
  have hzero : A * dI + dA * I = 0 := by
    ext p q
    have hfun : (fun z => ∑ s, gmat g z p s * (gmat g z)⁻¹ s q) = fun _ =>
        (1 : Matrix (Fin 3) (Fin 3) ℝ) p q := funext fun z => hid z p q
    have h0 : fderiv ℝ (fun z => ∑ s, gmat g z p s * (gmat g z)⁻¹ s q) w u = 0 := by
      rw [hfun]; simp
    have hdiff : ∀ s, DifferentiableAt ℝ (fun z => gmat g z p s * (gmat g z)⁻¹ s q) w :=
      fun s => ((hAc p s).differentiable one_ne_zero w).mul ((hIc s q).differentiable one_ne_zero w)
    rw [fderiv_fun_sum fun s _ => hdiff s] at h0
    simp only [FunLike.coe_sum, Finset.sum_apply] at h0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
    rw [← Finset.sum_add_distrib, ← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fderiv_fun_mul ((hAc p s).differentiable one_ne_zero w)
      ((hIc s q).differentiable one_ne_zero w)]
    simp only [add_apply, smul_apply, smul_eq_mul, ← hdA,
      dI, Matrix.of_apply, A, I, gmat]
    ring
  have hIA : I * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_gmat hpos w)
  have hdI : dI = -(I * dA * I) := by
    have : dI = I * (A * dI) := by rw [← Matrix.mul_assoc, hIA, Matrix.one_mul]
    rw [this, eq_neg_of_add_eq_zero_left hzero]
    simp [Matrix.mul_assoc]
  have := congrFun (congrFun hdI m) q
  simpa [dI] using this

lemma abs_triple_le {N M : ℝ} (hN : 0 ≤ N) (I D : Matrix (Fin 3) (Fin 3) ℝ)
    (hI : ∀ p s, |I p s| ≤ N) (hD : ∀ p s, |D p s| ≤ M) (m q : Fin 3) :
    |(I * D * I) m q| ≤ 9 * N ^ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hD 0 0)
  simp only [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s, |(∑ p, I m p * D p s) * I s q|
      ≤ ∑ _s : Fin 3, (3 * (N * M)) * N := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (hI s q) (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ p, |I m p * D p s| ≤ ∑ _p : Fin 3, N * M := Finset.sum_le_sum fun p _ => by
              rw [abs_mul]; exact mul_le_mul (hI m p) (hD p s) (abs_nonneg _) hN
          _ = 3 * (N * M) := by simp
    _ = 9 * N ^ 2 * M := by simp; ring

/-- **The derivative of `chr` at one point.** For a `C²` metric `g`, positive definite everywhere,
with `|(g⁻¹)ₚₛ| ≤ N`, `|∂_u g(e_a, e_b)| ≤ M₁ |u|` and `|∂_u (∂_k g(e_a, e_b))| ≤ M₂ |u|` at `w`,
`|∂_u Γ^m_{ij}| ≤ 3 (27/2 N² M₁² + 3/2 N M₂) |u|`. -/
theorem abs_fderiv_chr_le (hg : ContDiff ℝ 2 g) (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) {w : E3}
    {N M1 M2 : ℝ} (hN : 0 ≤ N) (hM1 : 0 ≤ M1)
    (hinv : ∀ p s, |(gmat g w)⁻¹ p s| ≤ N)
    (h1 : ∀ u a b, |fderiv ℝ g w u (e a) (e b)| ≤ M1 * ‖u‖)
    (h2 : ∀ u k a b, |fderiv ℝ (fun z => dg g z k a b) w u| ≤ M2 * ‖u‖)
    (m i j : Fin 3) (u : E3) :
    |fderiv ℝ (fun z => chr g z m i j) w u| ≤
      3 * (27 / 2 * N ^ 2 * M1 ^ 2 + 3 / 2 * N * M2) * ‖u‖ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hM2 : 0 ≤ M2 := by
    have := h2 (e 0) 0 0 0
    rw [norm_e, mul_one] at this
    exact (abs_nonneg _).trans this
  have hIc : ∀ p s, ContDiff ℝ 1 fun z => (gmat g z)⁻¹ p s := fun p s =>
    contDiff_matrix_inv_apply (contDiff_gmat_apply hg1)
      (fun z => (isUnit_det_gmat hpos z).ne_zero) p s
  have hdgc : ∀ k a b, ContDiff ℝ 1 fun z => dg g z k a b := fun k a b =>
    contDiff_dg (n := 1) (hg.of_le (by norm_num)) k a b
  have hLc : ∀ l, ContDiff ℝ 1 fun z => chrL g z l i j := fun l =>
    (((hdgc i l j).add (hdgc j l i)).sub (hdgc l i j)).div_const _
  have hdiff : ∀ l, DifferentiableAt ℝ (fun z => (gmat g z)⁻¹ m l * chrL g z l i j) w :=
    fun l => ((hIc m l).differentiable one_ne_zero w).mul ((hLc l).differentiable one_ne_zero w)
  have hchr : (fun z => chr g z m i j) = fun z => ∑ l, (gmat g z)⁻¹ m l * chrL g z l i j := rfl
  rw [hchr, fderiv_fun_sum fun l _ => hdiff l]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  -- the pieces
  have hdg0 : ∀ k a b, |dg g w k a b| ≤ M1 := fun k a b => by
    have := h1 (e k) a b; rwa [norm_e, mul_one] at this
  have hL0 : ∀ l, |chrL g w l i j| ≤ 3 / 2 * M1 := fun l => by
    simp only [chrL]
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    have := abs_add_three (dg g w i l j) (dg g w j l i) (-dg g w l i j)
    rw [abs_neg, ← sub_eq_add_neg] at this
    linarith [hdg0 i l j, hdg0 j l i, hdg0 l i j]
  have hL1 : ∀ l, |fderiv ℝ (fun z => chrL g z l i j) w u| ≤ 3 / 2 * M2 * ‖u‖ := fun l => by
    have hd : ∀ k a b, DifferentiableAt ℝ (fun z => dg g z k a b) w := fun k a b =>
      (hdgc k a b).differentiable one_ne_zero w
    have heq : (fun z => chrL g z l i j) =
        fun z => (dg g z i l j + dg g z j l i - dg g z l i j) / 2 := rfl
    have hh := (((hd i l j).hasFDerivAt.fun_add (hd j l i).hasFDerivAt).fun_sub
      (hd l i j).hasFDerivAt).const_mul (1 / 2 : ℝ)
    have heq' : (fun z => chrL g z l i j) =
        fun z => (1 / 2 : ℝ) * (dg g z i l j + dg g z j l i - dg g z l i j) := by
      funext z; simp only [chrL]; ring
    rw [heq', hh.fderiv]
    simp only [smul_apply, sub_apply,
      add_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_add_three (fderiv ℝ (fun z => dg g z i l j) w u)
      (fderiv ℝ (fun z => dg g z j l i) w u) (-fderiv ℝ (fun z => dg g z l i j) w u)
    rw [abs_neg, ← sub_eq_add_neg] at this
    have := h2 u i l j; have := h2 u j l i; have := h2 u l i j
    nlinarith [norm_nonneg u]
  have hI1 : ∀ l, |fderiv ℝ (fun z => (gmat g z)⁻¹ m l) w u| ≤ 9 * N ^ 2 * (M1 * ‖u‖) :=
    fun l => by
      rw [fderiv_inv_gmat hg1 hpos w u m l, abs_neg]
      exact abs_triple_le hN _ _ hinv (fun p s => by simpa using h1 u p s) m l
  calc |∑ l, fderiv ℝ (fun z => (gmat g z)⁻¹ m l * chrL g z l i j) w u|
      ≤ ∑ l, |fderiv ℝ (fun z => (gmat g z)⁻¹ m l * chrL g z l i j) w u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, (27 / 2 * N ^ 2 * M1 ^ 2 + 3 / 2 * N * M2) * ‖u‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [fderiv_fun_mul ((hIc m l).differentiable one_ne_zero w)
          ((hLc l).differentiable one_ne_zero w)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have a1 := mul_le_mul (hinv m l) (hL1 l) (abs_nonneg _) hN
        have a2 := mul_le_mul (hL0 l) (hI1 l) (abs_nonneg _) (by positivity)
        nlinarith [norm_nonneg u]
    _ = 3 * (27 / 2 * N ^ 2 * M1 ^ 2 + 3 / 2 * N * M2) * ‖u‖ := by simp; ring

/-- The operator-norm form of `abs_fderiv_chr_le`. -/
theorem norm_fderiv_chr_le (hg : ContDiff ℝ 2 g) (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) {w : E3}
    {N M1 M2 : ℝ} (hN : 0 ≤ N) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hinv : ∀ p s, |(gmat g w)⁻¹ p s| ≤ N)
    (h1 : ∀ u a b, |fderiv ℝ g w u (e a) (e b)| ≤ M1 * ‖u‖)
    (h2 : ∀ u k a b, |fderiv ℝ (fun z => dg g z k a b) w u| ≤ M2 * ‖u‖) (m i j : Fin 3) :
    ‖fderiv ℝ (fun z => chr g z m i j) w‖ ≤ 3 * (27 / 2 * N ^ 2 * M1 ^ 2 + 3 / 2 * N * M2) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
    rw [Real.norm_eq_abs]
    exact abs_fderiv_chr_le hg hpos hN hM1 hinv h1 h2 m i j u

end Generic

/-! ## The second derivative of a pulled-back metric -/

section Pull

/-- The product rule for a field of bilinear forms evaluated on two vector fields. -/
theorem fderiv_bilin_apply {K : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {p q : E3 → E3} {w : E3}
    (hK : DifferentiableAt ℝ K w) (hp : DifferentiableAt ℝ p w) (hq : DifferentiableAt ℝ q w)
    (u : E3) :
    fderiv ℝ (fun z => K z (p z) (q z)) w u =
      fderiv ℝ K w u (p w) (q w) + K w (fderiv ℝ p w u) (q w) + K w (p w) (fderiv ℝ q w u) := by
  have h := (hK.hasFDerivAt.clm_apply hp.hasFDerivAt).clm_apply hq.hasFDerivAt
  rw [h.fderiv]
  simp
  ring

/-- The product rule for a field of trilinear forms evaluated on three vector fields. -/
theorem fderiv_trilin_apply {L : E3 → E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ} {p q s : E3 → E3} {w : E3}
    (hL : DifferentiableAt ℝ L w) (hp : DifferentiableAt ℝ p w) (hq : DifferentiableAt ℝ q w)
    (hs : DifferentiableAt ℝ s w) (u : E3) :
    fderiv ℝ (fun z => L z (p z) (q z) (s z)) w u =
      fderiv ℝ L w u (p w) (q w) (s w) + L w (fderiv ℝ p w u) (q w) (s w) +
        L w (p w) (fderiv ℝ q w u) (s w) + L w (p w) (q w) (fderiv ℝ s w u) := by
  have h := ((hL.hasFDerivAt.clm_apply hp.hasFDerivAt).clm_apply hq.hasFDerivAt).clm_apply
    hs.hasFDerivAt
  rw [h.fderiv]
  simp
  ring

variable {Φ : E3 → E3} {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

lemma differentiableAt_fderiv_apply (hΦ : ContDiff ℝ 3 Φ) (w a : E3) :
    DifferentiableAt ℝ (fun z => fderiv ℝ Φ z a) w :=
  ((((hΦ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) w).clm_apply
    (differentiableAt_const a))

lemma fderiv_fderiv_apply (hΦ : ContDiff ℝ 3 Φ) (w a u : E3) :
    fderiv ℝ (fun z => fderiv ℝ Φ z a) w u = fderiv ℝ (fderiv ℝ Φ) w u a := by
  rw [fderiv_clm_apply (((hΦ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) w)
    (differentiableAt_const a)]
  simp

lemma differentiableAt_fderiv2_apply (hΦ : ContDiff ℝ 3 Φ) (w c a : E3) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ Φ) z c a) w := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Φ)) :=
    (hΦ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact ((h2.differentiable one_ne_zero w).clm_apply (differentiableAt_const c)).clm_apply
    (differentiableAt_const a)

lemma fderiv_fderiv2_apply (hΦ : ContDiff ℝ 3 Φ) (w c a u : E3) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ Φ) z c a) w u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) w u c a := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Φ)) :=
    (hΦ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hd := h2.differentiable one_ne_zero w
  rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const c)) (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const c)]
  simp

/-- `∂_k [G(Φ)(DΦ e_a, DΦ e_b)]` as a function of the point, by `fderiv_pull_apply`. -/
theorem dg_pull_eq (hΦ : ContDiff ℝ 3 Φ) (hG : Differentiable ℝ G) (z : E3) (k a b : Fin 3) :
    fderiv ℝ (fun z => G (Φ z) (fderiv ℝ Φ z (e a)) (fderiv ℝ Φ z (e b))) z (e k) =
      fderiv ℝ G (Φ z) (fderiv ℝ Φ z (e k)) (fderiv ℝ Φ z (e a)) (fderiv ℝ Φ z (e b)) +
      G (Φ z) (fderiv ℝ (fderiv ℝ Φ) z (e k) (e a)) (fderiv ℝ Φ z (e b)) +
      G (Φ z) (fderiv ℝ Φ z (e a)) (fderiv ℝ (fderiv ℝ Φ) z (e k) (e b)) :=
  fderiv_pull_apply (hΦ.of_le (by norm_num)) (hG _) _ _ _

/-- **The second derivative of `Φ^* G`, bounded.** With `|DΦ a| ≤ D₁|a|`, `|D²Φ| ≤ D₂`,
`|D³Φ| ≤ D₃` at `w` and `|G|, |DG|, |D²G| ≤ B` at `Φ w`,
`|∂_u ∂_k (Φ^* G)(e_a, e_b)| ≤ B (D₁⁴ + 5 D₁² D₂ + 2 D₁ D₃ + 2 D₂²) |u|`. -/
theorem abs_fderiv_dg_pull_le (hΦ : ContDiff ℝ 3 Φ) (hG : ContDiff ℝ 2 G) {w : E3}
    {B D1 D2 D3 : ℝ} (hB : 0 ≤ B)
    (hG0 : ∀ x y, |G (Φ w) x y| ≤ B * ‖x‖ * ‖y‖)
    (hG1 : ∀ v x y, |fderiv ℝ G (Φ w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖)
    (hG2 : ∀ v' v x y, |fderiv ℝ (fderiv ℝ G) (Φ w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖)
    (hP1 : ∀ a, ‖fderiv ℝ Φ w a‖ ≤ D1 * ‖a‖)
    (hP2 : ∀ c a, ‖fderiv ℝ (fderiv ℝ Φ) w c a‖ ≤ D2 * ‖c‖ * ‖a‖)
    (hP3 : ∀ u c a, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) w u c a‖ ≤ D3 * ‖u‖ * ‖c‖ * ‖a‖)
    (k a b : Fin 3) (u : E3) :
    |fderiv ℝ (fun z => fderiv ℝ (fun z => G (Φ z) (fderiv ℝ Φ z (e a)) (fderiv ℝ Φ z (e b))) z
        (e k)) w u| ≤
      B * (D1 ^ 4 + 5 * D1 ^ 2 * D2 + 2 * D1 * D3 + 2 * D2 ^ 2) * ‖u‖ := by
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hDG : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  rw [show (fun z => fderiv ℝ (fun z => G (Φ z) (fderiv ℝ Φ z (e a)) (fderiv ℝ Φ z (e b))) z (e k))
    = fun z => fderiv ℝ G (Φ z) (fderiv ℝ Φ z (e k)) (fderiv ℝ Φ z (e a)) (fderiv ℝ Φ z (e b)) +
      G (Φ z) (fderiv ℝ (fderiv ℝ Φ) z (e k) (e a)) (fderiv ℝ Φ z (e b)) +
      G (Φ z) (fderiv ℝ Φ z (e a)) (fderiv ℝ (fderiv ℝ Φ) z (e k) (e b)) from
    funext fun z => dg_pull_eq hΦ hGd z k a b]
  have hLd : DifferentiableAt ℝ (fun z => fderiv ℝ G (Φ z)) w := (hDG _).comp w (hΦd w)
  have hKd : DifferentiableAt ℝ (fun z => G (Φ z)) w := (hGd _).comp w (hΦd w)
  have hpa := fun c => differentiableAt_fderiv_apply hΦ w c
  have hqa := fun c a => differentiableAt_fderiv2_apply hΦ w c a
  have t1 := fderiv_trilin_apply hLd (hpa (e k)) (hpa (e a)) (hpa (e b)) u
  have t2 := fderiv_bilin_apply hKd (hqa (e k) (e a)) (hpa (e b)) u
  have t3 := fderiv_bilin_apply hKd (hpa (e a)) (hqa (e k) (e b)) u
  have hdL : fderiv ℝ (fun z => fderiv ℝ G (Φ z)) w = (fderiv ℝ (fderiv ℝ G) (Φ w)).comp
      (fderiv ℝ Φ w) := fderiv_comp w (hDG _) (hΦd w)
  have hdK : fderiv ℝ (fun z => G (Φ z)) w = (fderiv ℝ G (Φ w)).comp (fderiv ℝ Φ w) :=
    fderiv_comp w (hGd _) (hΦd w)
  rw [hdL] at t1
  rw [hdK] at t2 t3
  simp only [ContinuousLinearMap.comp_apply, fderiv_fderiv_apply hΦ, fderiv_fderiv2_apply hΦ]
    at t1 t2 t3
  rw [fderiv_fun_add ((((hLd.clm_apply (hpa (e k))).clm_apply (hpa (e a))).clm_apply
      (hpa (e b))).fun_add ((hKd.clm_apply (hqa (e k) (e a))).clm_apply (hpa (e b))))
      ((hKd.clm_apply (hpa (e a))).clm_apply (hqa (e k) (e b))),
    fderiv_fun_add (((hLd.clm_apply (hpa (e k))).clm_apply (hpa (e a))).clm_apply (hpa (e b)))
      ((hKd.clm_apply (hqa (e k) (e a))).clm_apply (hpa (e b)))]
  simp only [add_apply]
  rw [t1, t2, t3]
  clear t1 t2 t3 hdL hdK
  set P := fderiv ℝ Φ w
  set Q := fderiv ℝ (fderiv ℝ Φ) w
  set R := fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) w
  have hPe : ∀ c, ‖P (e c)‖ ≤ D1 := fun c => by simpa [norm_e] using hP1 (e c)
  have hPu : ‖P u‖ ≤ D1 * ‖u‖ := hP1 u
  have hQe : ∀ c c', ‖Q (e c) (e c')‖ ≤ D2 := fun c c' => by simpa [norm_e] using hP2 (e c) (e c')
  have hQu : ∀ c, ‖Q u (e c)‖ ≤ D2 * ‖u‖ := fun c => by simpa [norm_e] using hP2 u (e c)
  have hRu : ∀ c c', ‖R u (e c) (e c')‖ ≤ D3 * ‖u‖ := fun c c' => by
    simpa [norm_e] using hP3 u (e c) (e c')
  have hu := norm_nonneg u
  -- the ten terms
  have b1 := hG2 (P u) (P (e k)) (P (e a)) (P (e b))
  have b2 := hG1 (Q u (e k)) (P (e a)) (P (e b))
  have b3 := hG1 (P (e k)) (Q u (e a)) (P (e b))
  have b4 := hG1 (P (e k)) (P (e a)) (Q u (e b))
  have b5 := hG1 (P u) (Q (e k) (e a)) (P (e b))
  have b6 := hG0 (R u (e k) (e a)) (P (e b))
  have b7 := hG0 (Q (e k) (e a)) (Q u (e b))
  have b8 := hG1 (P u) (P (e a)) (Q (e k) (e b))
  have b9 := hG0 (Q u (e a)) (Q (e k) (e b))
  have b10 := hG0 (P (e a)) (R u (e k) (e b))
  have n1 := norm_nonneg (P u); have n2 := norm_nonneg (P (e k))
  have n3 := norm_nonneg (P (e a)); have n4 := norm_nonneg (P (e b))
  -- each product bound
  have m4 : ∀ {a1 a2 a3 a4 c1 c2 c3 c4 : ℝ}, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → a1 ≤ c1 →
      a2 ≤ c2 → a3 ≤ c3 → a4 ≤ c4 → B * a1 * a2 * a3 * a4 ≤ B * c1 * c2 * c3 * c4 := by
    intro a1 a2 a3 a4 c1 c2 c3 c4 h1 h2 h3 h4 g1 g2 g3 g4
    have e1 := mul_le_mul_of_nonneg_left g1 hB
    have e2 := mul_le_mul e1 g2 h2 (mul_nonneg hB (h1.trans g1))
    have e3 := mul_le_mul e2 g3 h3 (mul_nonneg (mul_nonneg hB (h1.trans g1)) (h2.trans g2))
    exact mul_le_mul e3 g4 h4 (mul_nonneg (mul_nonneg (mul_nonneg hB (h1.trans g1))
      (h2.trans g2)) (h3.trans g3))
  have m3 : ∀ {a1 a2 a3 c1 c2 c3 : ℝ}, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → a1 ≤ c1 →
      a2 ≤ c2 → a3 ≤ c3 → B * a1 * a2 * a3 ≤ B * c1 * c2 * c3 := by
    intro a1 a2 a3 c1 c2 c3 h1 h2 h3 g1 g2 g3
    have e1 := mul_le_mul_of_nonneg_left g1 hB
    have e2 := mul_le_mul e1 g2 h2 (mul_nonneg hB (h1.trans g1))
    exact mul_le_mul e2 g3 h3 (mul_nonneg (mul_nonneg hB (h1.trans g1)) (h2.trans g2))
  have m2 : ∀ {a1 a2 c1 c2 : ℝ}, 0 ≤ a1 → 0 ≤ a2 → a1 ≤ c1 → a2 ≤ c2 →
      B * a1 * a2 ≤ B * c1 * c2 := by
    intro a1 a2 c1 c2 h1 h2 g1 g2
    exact mul_le_mul (mul_le_mul_of_nonneg_left g1 hB) g2 h2 (mul_nonneg hB (h1.trans g1))
  have c1 := b1.trans (m4 n1 n2 n3 n4 hPu (hPe k) (hPe a) (hPe b))
  have c2 := b2.trans (m3 (norm_nonneg _) n3 n4 (hQu k) (hPe a) (hPe b))
  have c3 := b3.trans (m3 n2 (norm_nonneg _) n4 (hPe k) (hQu a) (hPe b))
  have c4 := b4.trans (m3 n2 n3 (norm_nonneg _) (hPe k) (hPe a) (hQu b))
  have c5 := b5.trans (m3 n1 (norm_nonneg _) n4 hPu (hQe k a) (hPe b))
  have c6 := b6.trans (m2 (norm_nonneg _) n4 (hRu k a) (hPe b))
  have c7 := b7.trans (m2 (norm_nonneg _) (norm_nonneg _) (hQe k a) (hQu b))
  have c8 := b8.trans (m3 n1 n3 (norm_nonneg _) hPu (hPe a) (hQe k b))
  have c9 := b9.trans (m2 (norm_nonneg _) (norm_nonneg _) (hQu a) (hQe k b))
  have c10 := b10.trans (m2 n3 (norm_nonneg _) (hPe a) (hRu k b))
  have tri := fun x y z : ℝ => abs_add_three x y z
  calc _ ≤ |fderiv ℝ (fderiv ℝ G) (Φ w) (P u) (P (e k)) (P (e a)) (P (e b))| +
        |fderiv ℝ G (Φ w) (Q u (e k)) (P (e a)) (P (e b))| +
        |fderiv ℝ G (Φ w) (P (e k)) (Q u (e a)) (P (e b))| +
        |fderiv ℝ G (Φ w) (P (e k)) (P (e a)) (Q u (e b))| +
        (|fderiv ℝ G (Φ w) (P u) (Q (e k) (e a)) (P (e b))| +
          |G (Φ w) (R u (e k) (e a)) (P (e b))| + |G (Φ w) (Q (e k) (e a)) (Q u (e b))|) +
        (|fderiv ℝ G (Φ w) (P u) (P (e a)) (Q (e k) (e b))| +
          |G (Φ w) (Q u (e a)) (Q (e k) (e b))| + |G (Φ w) (P (e a)) (R u (e k) (e b))|) := by
        refine (abs_add_three _ _ _).trans ?_
        gcongr
        · refine (abs_add_le _ _).trans ?_
          gcongr
          exact (abs_add_three _ _ _).trans (by gcongr)
        · exact abs_add_three _ _ _
        · exact abs_add_three _ _ _
    _ ≤ B * (D1 ^ 4 + 5 * D1 ^ 2 * D2 + 2 * D1 * D3 + 2 * D2 ^ 2) * ‖u‖ := by
        linarith [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

end Pull

/-! ## The pulled metric of the polar cap chart -/

section Chart

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D}

/-- `∂_u g(e_a, e_b)` for `g = Ψ^* G`, by `fderiv_pull_apply`. -/
lemma fderiv_pullMetric_apply (hG : ContDiff ℝ 1 G) (w u : E3) (a b : Fin 3) :
    fderiv ℝ (pullMetric O r d η G) w u (e a) (e b) =
      fderiv ℝ G (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w u) (fderiv ℝ (Ψ O r d η) w (e a))
          (fderiv ℝ (Ψ O r d η) w (e b)) +
        G (Ψ O r d η w) (fderiv ℝ (fderiv ℝ (Ψ O r d η)) w u (e a))
          (fderiv ℝ (Ψ O r d η) w (e b)) +
        G (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w (e a))
          (fderiv ℝ (fderiv ℝ (Ψ O r d η)) w u (e b)) := by
  have hpd : DifferentiableAt ℝ (pullMetric O r d η G) w :=
    (contDiff_pullMetric (O := O) (r := r) (d := d) (η := η) hG).differentiable one_ne_zero w
  rw [← fderiv_apply_apply hpd]
  exact fderiv_pull_apply (contDiff_Ψ (n := 2)) ((hG.differentiable one_ne_zero) _) _ _ _

/-- `z ↦ ∂_k g(e_a, e_b)` for `g = Ψ^* G`, as the function `dg_pull_eq` differentiates. -/
lemma dg_pullMetric_fun (hG : ContDiff ℝ 1 G) (k a b : Fin 3) :
    (fun z => dg (pullMetric O r d η G) z k a b) = fun z =>
      fderiv ℝ (fun z => G (Ψ O r d η z) (fderiv ℝ (Ψ O r d η) z (e a))
        (fderiv ℝ (Ψ O r d η) z (e b))) z (e k) := by
  funext z
  have hpd : DifferentiableAt ℝ (pullMetric O r d η G) z :=
    (contDiff_pullMetric (O := O) (r := r) (d := d) (η := η) hG).differentiable one_ne_zero z
  simp only [dg, ← fderiv_apply_apply hpd]
  rfl

/-- `D³ Ψ_O (u, c, a) = O (D³ Ψ_id (u, c, a))`. -/
lemma fderiv3_Ψ_O (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (w u c a : E3) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (Ψ O r d η))) w u c a =
      O (fderiv ℝ (fderiv ℝ (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η))) w u c a) := by
  rw [← fderiv_fderiv2_apply (contDiff_Ψ (n := 3)), ← fderiv_fderiv2_apply (contDiff_Ψ (n := 3))]
  have h : (fun z => fderiv ℝ (fderiv ℝ (Ψ O r d η)) z c a) = fun z =>
      (O.toContinuousLinearEquiv : E3 →L[ℝ] E3)
        (fderiv ℝ (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η)) z c a) :=
    funext fun z => fderiv_fderiv_Ψ_O O r d η z c a
  have hd := differentiableAt_fderiv2_apply
    (contDiff_Ψ (n := 3) (O := LinearIsometryEquiv.refl ℝ E3) (r := r) (d := d) (η := η)) w c a
  have hh := (O.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt.comp w hd.hasFDerivAt
  rw [h]
  exact congrArg (fun L : E3 →L[ℝ] E3 => L u) hh.fderiv


/-- The third derivative of the reference chart, jointly continuous in `(r, d, w)`. -/
lemma continuous_D3 :
    Continuous fun x : (ℝ × ℝ) × E3 => fderiv ℝ (fderiv ℝ (fderiv ℝ (ΨF x.1))) x.2 := by
  have he : (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => fderiv ℝ (fderiv ℝ (ΨF x.1)) w) =
      (fun x : (ℝ × ℝ) × E3 => fderiv ℝ (fderiv ℝ (ΨF x.1)) x.2) ∘
        fun p : ((ℝ × ℝ) × E3) × E3 => ((p.1.1, p.2) : (ℝ × ℝ) × E3) := by
    funext p; rfl
  have h : ContDiff ℝ 1
      (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => fderiv ℝ (fderiv ℝ (ΨF x.1)) w) := by
    rw [he]; exact contDiff_D2.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (ContDiff.fderiv (m := 1) (n := 0) h contDiff_snd (by norm_num)).continuous

/-- **`D₃` uniform over a compact set of `(r, d, w)`**. -/
theorem exists_D3 {K : Set ((ℝ × ℝ) × E3)} (hK : IsCompact K) :
    ∃ D3 : ℝ, 0 ≤ D3 ∧ ∀ x ∈ K, ∀ u c a,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ΨF x.1))) x.2 u c a‖ ≤ D3 * ‖u‖ * ‖c‖ * ‖a‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_D3.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx u c a => ?_⟩
  set R := fderiv ℝ (fderiv ℝ (fderiv ℝ (ΨF x.1))) x.2
  have hR : ‖R‖ ≤ max C 0 := by
    have := hC x hx; rw [norm_norm] at this; exact this.trans (le_max_left _ _)
  calc ‖R u c a‖ ≤ ‖R u c‖ * ‖a‖ := (R u c).le_opNorm a
    _ ≤ ‖R u‖ * ‖c‖ * ‖a‖ := by gcongr; exact (R u).le_opNorm c
    _ ≤ ‖R‖ * ‖u‖ * ‖c‖ * ‖a‖ := by gcongr; exact R.le_opNorm u
    _ ≤ max C 0 * ‖u‖ * ‖c‖ * ‖a‖ := by gcongr

/-- The constant `X1` from the class bounds and the chart constants. -/
def X1 (B cG D1 D2 D3 σ : ℝ) : ℝ :=
  3 * (27 / 2 * ((cG * σ ^ 2)⁻¹) ^ 2 * (B * D1 ^ 3 + 2 * B * D1 * D2) ^ 2 +
    3 / 2 * (cG * σ ^ 2)⁻¹ * (B * (D1 ^ 4 + 5 * D1 ^ 2 * D2 + 2 * D1 * D3 + 2 * D2 ^ 2)))

/-- The constant `X0` (`C_ref` of `exists_Cref_class`). -/
def X0 (B cG D1 D2 σ : ℝ) : ℝ := 3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * (B * D1 ^ 3 + 2 * B * D1 * D2)))

/-- **`X1` at one point of the chart**: from the class bounds at `Ψ w` and the chart bounds
`D₁, D₂, D₃, σ` at `w`. -/
theorem norm_fderiv_chr_pull_le (hG : ContDiff ℝ 3 G) (hGc : ∀ z, IsCoercive (G z))
    (hs : 0 < s₀ r d η) {w : E3} {B cG D1 D2 D3 σ : ℝ} (hcG : 0 < cG) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3)
    (hG0 : ∀ x y, |G (Ψ O r d η w) x y| ≤ B * ‖x‖ * ‖y‖)
    (hG1 : ∀ v x y, |fderiv ℝ G (Ψ O r d η w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖)
    (hG2 : ∀ v' v x y,
      |fderiv ℝ (fderiv ℝ G) (Ψ O r d η w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖)
    (hGc' : ∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d η w) x x)
    (hP1 : ∀ a, ‖fderiv ℝ (Ψ O r d η) w a‖ ≤ D1 * ‖a‖)
    (hP2 : ∀ c a, ‖fderiv ℝ (fderiv ℝ (Ψ O r d η)) w c a‖ ≤ D2 * ‖c‖ * ‖a‖)
    (hP3 : ∀ u c a, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Ψ O r d η))) w u c a‖ ≤ D3 * ‖u‖ * ‖c‖ * ‖a‖)
    (hPσ : ∀ a, σ * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d η) w a‖) (m i j : Fin 3) :
    ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1 B cG D1 D2 D3 σ := by
  set g := pullMetric O r d η G
  have hG1' : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := contDiff_pullMetric (hG.of_le (by norm_num))
  have hpos : ∀ w a, a ≠ 0 → 0 < g w a a := fun w a ha => pullMetric_pos hs hGc w a ha
  set P := fderiv ℝ (Ψ O r d η) w
  set Q := fderiv ℝ (fderiv ℝ (Ψ O r d η)) w
  have hμ : 0 < cG * σ ^ 2 := by positivity
  have hinv : ∀ p q, |(gmat g w)⁻¹ p q| ≤ (cG * σ ^ 2)⁻¹ := by
    intro p
    refine abs_inv_apply_le hμ (fun v => ?_) p
    rw [dotProduct_gmat]
    set V : E3 := ∑ i, v i • e i
    have hV : ‖V‖ ^ 2 = ∑ i, v i ^ 2 := norm_sq_sum_smul_e v
    have h1 : g w V V = G (Ψ O r d η w) (P V) (P V) := rfl
    have h2 := hGc' (P V)
    have h3 : σ * ‖V‖ ≤ ‖P V‖ := hPσ V
    have h4 : (σ * ‖V‖) ^ 2 ≤ ‖P V‖ ^ 2 := by
      have : 0 ≤ σ * ‖V‖ := by positivity
      nlinarith
    rw [h1, ← hV]
    nlinarith
  have hPe : ∀ k, ‖P (e k)‖ ≤ D1 := fun k => by simpa [norm_e] using hP1 (e k)
  have h1 : ∀ u a b, |fderiv ℝ g w u (e a) (e b)| ≤ (B * D1 ^ 3 + 2 * B * D1 * D2) * ‖u‖ := by
    intro u a b
    rw [fderiv_pullMetric_apply hG1']
    have hu := norm_nonneg u
    have hQ : ∀ c, ‖Q u (e c)‖ ≤ D2 * ‖u‖ := fun c => by simpa [norm_e] using hP2 u (e c)
    have t1 := (hG1 (P u) (P (e a)) (P (e b))).trans
      (show B * ‖P u‖ * ‖P (e a)‖ * ‖P (e b)‖ ≤ B * (D1 * ‖u‖) * D1 * D1 by
        gcongr
        · exact hP1 u
        · exact hPe a
        · exact hPe b)
    have t2 := (hG0 (Q u (e a)) (P (e b))).trans
      (show B * ‖Q u (e a)‖ * ‖P (e b)‖ ≤ B * (D2 * ‖u‖) * D1 by
        gcongr
        · exact hQ a
        · exact hPe b)
    have t3 := (hG0 (P (e a)) (Q u (e b))).trans
      (show B * ‖P (e a)‖ * ‖Q u (e b)‖ ≤ B * D1 * (D2 * ‖u‖) by
        gcongr
        · exact hPe a
        · exact hQ b)
    refine (abs_add_three _ _ _).trans ?_
    nlinarith
  have h2 : ∀ u k a b, |fderiv ℝ (fun z => dg g z k a b) w u| ≤
      B * (D1 ^ 4 + 5 * D1 ^ 2 * D2 + 2 * D1 * D3 + 2 * D2 ^ 2) * ‖u‖ := by
    intro u k a b
    rw [dg_pullMetric_fun hG1' k a b]
    exact abs_fderiv_dg_pull_le (contDiff_Ψ (n := 3)) (hG.of_le (by norm_num)) hB
      hG0 hG1 hG2 hP1 hP2 hP3 k a b u
  have := norm_fderiv_chr_le hg2 hpos (by positivity) (by positivity) (by positivity) hinv h1 h2
    m i j
  simpa [X1] using this

end Chart


/-! ## `X0` and `X1` over the class -/

section Class

/-- **`X1` explicit over the class, at the reference height.** There are chart constants
`D₁, D₂, D₃ ≥ 0`, `σ > 0`, depending only on `r₋, r₊, d₋, d₊, η₀, X, Y_max`, such that for every
rotation `O`, `r ∈ [r₋, r₊]`, `d ∈ [d₋, d₊]`, every `C³` coercive metric `G` and every
`w ∈ refSet` where `|G|, |DG|, |D²G| ≤ B` and `G ≥ c_G` at `Ψ w`,
`|Γ| ≤ X0` and `‖DΓ‖ ≤ X1` for the reference chart's Christoffel symbols. -/
theorem exists_X1_class {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 D3 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 ≤ D3 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 3 G → (∀ z, IsCoercive (G z)) → ∀ w ∈ refSet r d η₀ X Ymax,
        (∀ x y, |G (Ψ O r d 0 w) x y| ≤ B * ‖x‖ * ‖y‖) →
        (∀ v x y, |fderiv ℝ G (Ψ O r d 0 w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ v' v x y,
          |fderiv ℝ (fderiv ℝ G) (Ψ O r d 0 w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d 0 w) x x) →
        ∀ m i j, |chr (pullMetric O r d 0 G) w m i j| ≤ X0 B cG D1 D2 σ ∧
          ‖fderiv ℝ (fun z => chr (pullMetric O r d 0 G) z m i j) w‖ ≤ X1 B cG D1 D2 D3 σ := by
  set W0 := |Real.log (1 - η₀ / ((1 + dlo) * rlo))| + |Real.log (1 + X / ((1 + dlo) * rlo))|
  set K : Set ((ℝ × ℝ) × E3) := (Icc rlo rhi ×ˢ Icc dlo dhi) ×ˢ wBox W0 Ymax
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_wBox W0 Ymax)
  have hpos : ∀ x ∈ K, 0 < x.1.1 ∧ 0 ≤ x.1.2 := fun x hx =>
    ⟨hrlo.trans_le hx.1.1.1, hdlo.trans hx.1.2.1⟩
  obtain ⟨D1, D2, σ, hD1, hD2, hσ, hgeo⟩ := exists_chartGeom hK hpos
  obtain ⟨D3, hD3, hgeo3⟩ := exists_D3 hK
  refine ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ,
    fun {B cG} hB hcG O r d hr hd G hG hGc w hw hG0 hG1 hG2 hGc' m i j => ?_⟩
  have hx : ((r, d), w) ∈ K :=
    ⟨⟨hr, hd⟩, refSet_subset_wBox hrlo hdlo hη0 hη hX hr.1 hd.1 hw⟩
  obtain ⟨g1, g2, g3⟩ := hgeo _ hx
  have g4 := hgeo3 _ hx
  have hF : fderiv ℝ (ΨF (r, d)) = fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d 0) := rfl
  have hP1 : ∀ a, ‖fderiv ℝ (Ψ O r d 0) w a‖ ≤ D1 * ‖a‖ := fun a => by
    rw [fderiv_Ψ_O]
    simpa [hF] using g1 a
  have hP2 : ∀ c a, ‖fderiv ℝ (fderiv ℝ (Ψ O r d 0)) w c a‖ ≤ D2 * ‖c‖ * ‖a‖ := fun c a => by
    rw [fderiv_fderiv_Ψ_O, LinearIsometryEquiv.norm_map]
    simpa [hF] using g2 c a
  have hP3 : ∀ u c a, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Ψ O r d 0))) w u c a‖ ≤
      D3 * ‖u‖ * ‖c‖ * ‖a‖ := fun u c a => by
    rw [fderiv3_Ψ_O, LinearIsometryEquiv.norm_map]
    exact g4 u c a
  have hPσ : ∀ a, σ * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d 0) w a‖ := fun a => by
    rw [fderiv_Ψ_O]
    simpa [hF] using g3 a
  have hs : 0 < s₀ r d 0 := by simp only [s₀]; nlinarith [hr.1, hd.1]
  have hG1' : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  refine ⟨abs_chr_le (hG1'.differentiable one_ne_zero _)
    ((contDiff_pullMetric (O := O) (r := r) (d := d) (η := 0) hG1').differentiable one_ne_zero w)
    hcG hσ hB hD1 hD2 hG0 hG1 hGc' hP1 hP2 hPσ m i j, ?_⟩
  exact norm_fderiv_chr_pull_le hG hGc hs hcG hσ hB hD1 hD2 hD3 hG0 hG1 hG2 hGc' hP1 hP2 hP3 hPσ
    m i j

/-- **`H_chr` for C2: `X0` and `X1` at every height**, on `0 ≤ x ≤ X`, `|y| ≤ Y_max`, for every
`η ∈ [0, η₀]`, with constants depending only on the class bounds `B, c_G` (taken on the chart
image of `refSet`) and on `r₋, r₊, d₋, d₊, η₀, X, Y_max`. -/
theorem chr_bounds_class {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 D3 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 ≤ D3 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 3 G → (∀ z, IsCoercive (G z)) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x y, |G (Ψ O r d 0 w) x y| ≤ B * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ v x y,
          |fderiv ℝ G (Ψ O r d 0 w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ v' v x y,
          |fderiv ℝ (fderiv ℝ G) (Ψ O r d 0 w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d 0 w) x x) →
        ∀ η, 0 ≤ η → η ≤ η₀ → ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X →
          ynorm w ≤ Ymax → ∀ m i j,
          |chr (pullMetric O r d η G) w m i j| ≤ X0 B cG D1 D2 σ ∧
          ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1 B cG D1 D2 D3 σ := by
  obtain ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, h⟩ := exists_X1_class (rhi := rhi) (dhi := dhi)
    (Ymax := Ymax) hrlo hdlo hη0 hη hX
  refine ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, fun {B cG} hB hcG O r d hr hd G hG hGc hG0 hG1 hG2
    hGc' η hηn hηη w hx hxX hy m i j => ?_⟩
  have hr0 : 0 < r := hrlo.trans_le hr.1
  have hd0 : 0 ≤ d := hdlo.trans hd.1
  have hs : 0 < s₀ r d η := by simp only [s₀]; nlinarith [hr.1, hd.1]
  have hs0 : 0 < s₀ r d 0 := by simp only [s₀]; nlinarith [hr.1, hd.1]
  have hmem : shiftW r d η 0 w ∈ refSet r d η₀ X Ymax := by
    have hρ := ρc_shiftW (r := r) (d := d) hs hs0 w
    have hxs : xc r d 0 (shiftW r d η 0 w) = xc r d η w - η := by
      have h1 := ρc_eq (r := r) (d := d) (η := (0 : ℝ)) (shiftW r d η 0 w)
      have h2 := ρc_eq (r := r) (d := d) (η := η) w
      rw [hρ] at h1
      simp only [s₀] at h1 h2
      linarith
    refine ⟨by rw [hxs]; linarith, by rw [hxs]; linarith, ?_⟩
    simpa [ynorm, shiftW_apply_one, shiftW_apply_two] using hy
  obtain ⟨h0', h1'⟩ := h hB hcG O r d hr hd G hG hGc _ hmem (hG0 _ hmem) (hG1 _ hmem)
    (hG2 _ hmem) (hGc' _ hmem) m i j
  have hfun : (fun z => chr (pullMetric O r d η G) z m i j) =
      fun z => chr (pullMetric O r d 0 G) (z + Real.log (s₀ r d η / s₀ r d 0) • e 0) m i j :=
    funext fun z => chr_shiftW (O := O) (G := G) hs hs0 z m i j
  refine ⟨by rw [chr_shiftW (O := O) (G := G) hs hs0]; exact h0', ?_⟩
  have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => chr (pullMetric O r d 0 G) y m i j)
    (x := w) (Real.log (s₀ r d η / s₀ r d 0) • e 0)
  rw [hfun]
  exact (congrArg norm hcomp).le.trans h1'

/-- **`chr_bounds_class` with the metric bounds at the one point used**: the class bounds are
needed only at `Ψ_η w` (`= Ψ_0 (shiftW w)`), not on all of `Ψ_0 '' refSet`. This is the form for a
caller whose bounds hold on a collar `Ucol` that contains `Ψ_η '' W` only. -/
theorem chr_bounds_class_at {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 D3 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 ≤ D3 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 3 G → (∀ z, IsCoercive (G z)) →
        ∀ η, 0 ≤ η → η ≤ η₀ → ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X →
          ynorm w ≤ Ymax →
          (∀ x y, |G (Ψ O r d η w) x y| ≤ B * ‖x‖ * ‖y‖) →
          (∀ v x y, |fderiv ℝ G (Ψ O r d η w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
          (∀ v' v x y,
            |fderiv ℝ (fderiv ℝ G) (Ψ O r d η w) v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖) →
          (∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d η w) x x) → ∀ m i j,
          |chr (pullMetric O r d η G) w m i j| ≤ X0 B cG D1 D2 σ ∧
          ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1 B cG D1 D2 D3 σ := by
  obtain ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, h⟩ := exists_X1_class (rhi := rhi) (dhi := dhi)
    (Ymax := Ymax) hrlo hdlo hη0 hη hX
  refine ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, fun {B cG} hB hcG O r d hr hd G hG hGc
    η hηn hηη w hx hxX hy hG0 hG1 hG2 hGc' m i j => ?_⟩
  have hs : 0 < s₀ r d η := by simp only [s₀]; nlinarith [hr.1, hd.1, hrlo, hdlo]
  have hs0 : 0 < s₀ r d 0 := by simp only [s₀]; nlinarith [hr.1, hd.1, hrlo, hdlo]
  have hmem : shiftW r d η 0 w ∈ refSet r d η₀ X Ymax := by
    have hρ := ρc_shiftW (r := r) (d := d) hs hs0 w
    have hxs : xc r d 0 (shiftW r d η 0 w) = xc r d η w - η := by
      have h1 := ρc_eq (r := r) (d := d) (η := (0 : ℝ)) (shiftW r d η 0 w)
      have h2 := ρc_eq (r := r) (d := d) (η := η) w
      rw [hρ] at h1
      simp only [s₀] at h1 h2
      linarith
    refine ⟨by rw [hxs]; linarith, by rw [hxs]; linarith, ?_⟩
    simpa [ynorm, shiftW_apply_one, shiftW_apply_two] using hy
  have hΨ : Ψ O r d 0 (shiftW r d η 0 w) = Ψ O r d η w := congrFun (Ψ_shiftW hs hs0) w
  obtain ⟨h0', h1'⟩ := h hB hcG O r d hr hd G hG hGc _ hmem (hΨ ▸ hG0) (hΨ ▸ hG1) (hΨ ▸ hG2)
    (hΨ ▸ hGc') m i j
  have hfun : (fun z => chr (pullMetric O r d η G) z m i j) =
      fun z => chr (pullMetric O r d 0 G) (z + Real.log (s₀ r d η / s₀ r d 0) • e 0) m i j :=
    funext fun z => chr_shiftW (O := O) (G := G) hs hs0 z m i j
  refine ⟨by rw [chr_shiftW (O := O) (G := G) hs hs0]; exact h0', ?_⟩
  have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => chr (pullMetric O r d 0 G) y m i j)
    (x := w) (Real.log (s₀ r d η / s₀ r d 0) • e 0)
  rw [hfun]
  exact (congrArg norm hcomp).le.trans h1'

end Class

end MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D

end
