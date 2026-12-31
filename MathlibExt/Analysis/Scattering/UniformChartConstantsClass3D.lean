/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UniformChartConstants3D

/-!
# `C_ref` explicit over the chart class (tensor rigidity)

Done: one bound `C_ref` on the coordinate Christoffel symbols of the reference chart, valid for
EVERY metric `G` of the class (`|G| ≤ B`, `|DG| ≤ B`, `G ≥ c_G` on the chart image), every
rotation `O`, every level `r ∈ [r₋, r₊]` and every `d ∈ [d₋, d₊]`; it depends only on these bounds
and on `η₀, X, Y_max` (`exists_Cref_class`).

## Main results

* `abs_inv_apply_le`: a `3 × 3` matrix with `v·Av ≥ μ|v|²` has `|(A⁻¹)ₘₗ| ≤ 1/μ`.
* `fderiv_pull_apply`: `∂_c [G(Φ)(DΦ a, DΦ b)] = DG(Φ)(DΦ c)(DΦ a, DΦ b) + G(Φ)(D²Φ(c, a), DΦ b)
  + G(Φ)(DΦ a, D²Φ(c, b))`.
* `abs_chr_le`: at one point, `|Γ^m_{ij}| ≤ 3 (c_G σ²)⁻¹ (3/2)(B D₁³ + 2 B D₁ D₂)` from
  `|DΨ a| ≤ D₁|a|`, `|D²Ψ(c, a)| ≤ D₂|c||a|`, `|DΨ a| ≥ σ|a|` and the metric bounds.
* `exists_chartGeom`: `D₁, D₂, σ > 0` uniform over `O`, `r ∈ [r₋, r₊]`, `d ∈ [d₋, d₊]` and
  `refSet` (compactness in `(r, d, w)`; `O` drops out since `Ψ_O = O ∘ Ψ_id`).
* `exists_Cref_class`: the class-uniform `C_ref`.

No mathematical novelty is claimed; the chart family is that of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

open Set Real Matrix

namespace MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D
open MathlibExt.Analysis.Scattering.UniformChartConstants3D

/-! ## The inverse Gram matrix -/

/-- **Inverse entries from coercivity**: `v·Av ≥ μ Σ vᵢ²` with `μ > 0` gives `|(A⁻¹)ₘₗ| ≤ 1/μ`. -/
theorem abs_inv_apply_le {A : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hq : ∀ v : Fin 3 → ℝ, μ * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (A *ᵥ v)) (m l : Fin 3) :
    |A⁻¹ m l| ≤ μ⁻¹ := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hq v
    rw [hv, dotProduct_zero] at this
    have hS : 0 < ∑ i, v i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
        (Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
    nlinarith
  set u : Fin 3 → ℝ := A⁻¹ *ᵥ Pi.single l 1
  have hAu : A *ᵥ u = Pi.single l 1 := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hum : u m = A⁻¹ m l := by simp [u]
  set S := ∑ i, u i ^ 2
  have h1 : μ * S ≤ u l := by
    have := hq u
    rwa [hAu, dotProduct_single, mul_one] at this
  have h2 : u l ^ 2 ≤ S := Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have h3 : u m ^ 2 ≤ S := Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSle : μ ^ 2 * S ≤ 1 := by
    rcases eq_or_lt_of_le hS0 with h | h
    · rw [← h]; simp
    · have : (μ * S) ^ 2 ≤ S := by
        have : 0 ≤ μ * S := by positivity
        nlinarith
      nlinarith
  rw [← hum]
  have hx : 0 ≤ μ * |u m| := by positivity
  have hx1 : μ * |u m| ≤ 1 := by
    have : (μ * |u m|) ^ 2 ≤ 1 := by rw [mul_pow, sq_abs]; nlinarith
    nlinarith
  calc |u m| = μ⁻¹ * (μ * |u m|) := by field_simp
    _ ≤ μ⁻¹ * 1 := by gcongr
    _ = μ⁻¹ := mul_one _

/-! ## The derivative of a pulled-back metric -/

/-- `∂_c [G(Φ)(DΦ a, DΦ b)]`, by the chain and product rules. -/
theorem fderiv_pull_apply {Φ : E3 → E3} {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {w : E3}
    (hΦ : ContDiff ℝ 2 Φ) (hG : DifferentiableAt ℝ G (Φ w)) (a b c : E3) :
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


/-! ## The Christoffel bound at one point -/

section OnePoint

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ} {G : Form3D} {w : E3}

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

lemma sum_smul_e_apply (v : Fin 3 → ℝ) (j : Fin 3) : (∑ i, v i • e i : E3) j = v j := by
  simp [e, Finset.sum_apply, Pi.single_apply]

lemma norm_sq_sum_smul_e (v : Fin 3 → ℝ) : ‖(∑ i, v i • e i : E3)‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [sum_smul_e_apply, Real.norm_eq_abs, sq_abs]

lemma dotProduct_gmat (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (w : E3) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (gmat g w *ᵥ v) = g w (∑ i, v i • e i) (∑ i, v i • e i) := by
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, gmat,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The Christoffel bound at one point**: from `|G| ≤ B`, `|DG| ≤ B`, `G ≥ c_G` at `Ψ w` and
`|DΨ a| ≤ D₁|a|`, `|D²Ψ(c, a)| ≤ D₂|c||a|`, `|DΨ a| ≥ σ|a|` at `w`,
`|Γ^m_{ij}(w)| ≤ 3 (c_G σ²)⁻¹ · (3/2)(B D₁³ + 2 B D₁ D₂)`. -/
theorem abs_chr_le (hG : DifferentiableAt ℝ G (Ψ O r d η w))
    (hpd : DifferentiableAt ℝ (pullMetric O r d η G) w) {B cG D1 D2 σ : ℝ} (hcG : 0 < cG)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hG0 : ∀ x y, |G (Ψ O r d η w) x y| ≤ B * ‖x‖ * ‖y‖)
    (hG1 : ∀ v x y, |fderiv ℝ G (Ψ O r d η w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖)
    (hGc : ∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d η w) x x)
    (hP1 : ∀ a, ‖fderiv ℝ (Ψ O r d η) w a‖ ≤ D1 * ‖a‖)
    (hP2 : ∀ c a, ‖fderiv ℝ (fderiv ℝ (Ψ O r d η)) w c a‖ ≤ D2 * ‖c‖ * ‖a‖)
    (hPσ : ∀ a, σ * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d η) w a‖) (m i j : Fin 3) :
    |chr (pullMetric O r d η G) w m i j| ≤
      3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * (B * D1 ^ 3 + 2 * B * D1 * D2))) := by
  set g := pullMetric O r d η G
  set P := fderiv ℝ (Ψ O r d η) w
  set Q := fderiv ℝ (fderiv ℝ (Ψ O r d η)) w
  set M := B * D1 ^ 3 + 2 * B * D1 * D2
  have hPe : ∀ k, ‖P (e k)‖ ≤ D1 := fun k => by simpa [norm_e] using hP1 (e k)
  have hQe : ∀ k l, ‖Q (e k) (e l)‖ ≤ D2 := fun k l => by simpa [norm_e] using hP2 (e k) (e l)
  have hdg : ∀ k a b, |dg g w k a b| ≤ M := by
    intro k a b
    have h1 : dg g w k a b =
        fderiv ℝ (fun z => G (Ψ O r d η z) (fderiv ℝ (Ψ O r d η) z (e a))
          (fderiv ℝ (Ψ O r d η) z (e b))) w (e k) := by
      simp only [dg, g, ← fderiv_apply_apply hpd]
      rfl
    rw [h1, fderiv_pull_apply contDiff_Ψ hG]
    have t1 : |fderiv ℝ G (Ψ O r d η w) (P (e k)) (P (e a)) (P (e b))| ≤ B * D1 ^ 3 := by
      refine (hG1 _ _ _).trans ?_
      have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hPe k) hB) (hPe a)
        (norm_nonneg _) (by positivity)) (hPe b) (norm_nonneg _) (by positivity)
      nlinarith
    have t2 : |G (Ψ O r d η w) (Q (e k) (e a)) (P (e b))| ≤ B * D1 * D2 := by
      refine (hG0 _ _).trans ?_
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hQe k a) hB) (hPe b) (norm_nonneg _)
        (by positivity)
      nlinarith
    have t3 : |G (Ψ O r d η w) (P (e a)) (Q (e k) (e b))| ≤ B * D1 * D2 := by
      refine (hG0 _ _).trans ?_
      have := mul_le_mul (mul_le_mul_of_nonneg_left (hPe a) hB) (hQe k b) (norm_nonneg _)
        (by positivity)
      nlinarith
    calc |_ + _ + _| ≤ |fderiv ℝ G (Ψ O r d η w) (P (e k)) (P (e a)) (P (e b))| +
          |G (Ψ O r d η w) (Q (e k) (e a)) (P (e b))| +
          |G (Ψ O r d η w) (P (e a)) (Q (e k) (e b))| := abs_add_three _ _ _
      _ ≤ M := by simp only [M]; linarith
  have hchrL : ∀ l, |chrL g w l i j| ≤ 3 / 2 * M := by
    intro l
    simp only [chrL]
    rw [abs_div, abs_two]
    have := abs_add_three (dg g w i l j) (dg g w j l i) (-dg g w l i j)
    rw [abs_neg] at this
    have h := hdg i l j; have h' := hdg j l i; have h'' := hdg l i j
    rw [div_le_iff₀ two_pos]
    calc |dg g w i l j + dg g w j l i - dg g w l i j|
        = |dg g w i l j + dg g w j l i + -dg g w l i j| := by ring_nf
      _ ≤ _ := this
      _ ≤ 3 / 2 * M * 2 := by linarith
  have hμ : 0 < cG * σ ^ 2 := by positivity
  have hinv : ∀ l, |(gmat g w)⁻¹ m l| ≤ (cG * σ ^ 2)⁻¹ := by
    refine abs_inv_apply_le hμ (fun v => ?_) m
    rw [dotProduct_gmat]
    set V : E3 := ∑ i, v i • e i
    have hV : ‖V‖ ^ 2 = ∑ i, v i ^ 2 := norm_sq_sum_smul_e v
    have h1 : g w V V = G (Ψ O r d η w) (P V) (P V) := rfl
    have h2 := hGc (P V)
    have h3 : σ * ‖V‖ ≤ ‖P V‖ := hPσ V
    have h4 : (σ * ‖V‖) ^ 2 ≤ ‖P V‖ ^ 2 := by
      have : 0 ≤ σ * ‖V‖ := by positivity
      nlinarith
    rw [h1, ← hV]
    nlinarith
  simp only [chr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM : 0 ≤ M := by positivity
  calc ∑ l, |(gmat g w)⁻¹ m l * chrL g w l i j|
      ≤ ∑ _l : Fin 3, (cG * σ ^ 2)⁻¹ * (3 / 2 * M) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hinv l) (hchrL l) (abs_nonneg _) (by positivity)
    _ = 3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * M)) := by simp

end OnePoint


/-! ## The chart geometry, uniform over the class -/

section Geom

/-- The chart at rotation `id` as a function of `(r, d)` (reference height `η = 0`). -/
def ΨF (q : ℝ × ℝ) (w : E3) : E3 := Ψ (LinearIsometryEquiv.refl ℝ E3) q.1 q.2 0 w

lemma Ψ_eq_O (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (w : E3) :
    Ψ O r d η w = O (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η w) := by
  simp [Ψ, x₀, map_add, map_smul, map_neg]

lemma ΨF_eq (q : ℝ × ℝ) (w : E3) :
    ΨF q w = -((q.2 * q.1) • e 0) + ((1 + q.2) * q.1 * rexp (w 0)) • uhat w := by
  simp [ΨF, Ψ, x₀, ρc, s₀, smul_smul]

lemma contDiff_ΨF : ContDiff ℝ 3 (Function.uncurry ΨF) := by
  have h : Function.uncurry ΨF = fun p : (ℝ × ℝ) × E3 =>
      -((p.1.2 * p.1.1) • e 0) + ((1 + p.1.2) * p.1.1 * rexp (p.2 0)) • uhat p.2 := by
    funext p; exact ΨF_eq p.1 p.2
  rw [h]
  have h1 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × E3 => p.1.1 := contDiff_fst.fst
  have h2 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × E3 => p.1.2 := contDiff_fst.snd
  have h3 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × E3 => rexp (p.2 0) :=
    Real.contDiff_exp.comp ((contDiff_coord 0).comp contDiff_snd)
  have h4 : ContDiff ℝ 3 fun p : (ℝ × ℝ) × E3 => uhat p.2 := contDiff_uhat.comp contDiff_snd
  exact ((h2.mul h1).smul contDiff_const).neg.add
    (((contDiff_const.add h2).mul h1).mul h3 |>.smul h4)

lemma contDiff_D1 : ContDiff ℝ 2 fun x : (ℝ × ℝ) × E3 => fderiv ℝ (ΨF x.1) x.2 := by
  have he : (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => ΨF x.1 w) =
      Function.uncurry ΨF ∘ fun p : ((ℝ × ℝ) × E3) × E3 => (p.1.1, p.2) := by
    funext p; rfl
  have h : ContDiff ℝ 3 (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => ΨF x.1 w) := by
    rw [he]; exact contDiff_ΨF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (m := 3) (n := 2) h contDiff_snd (by norm_num)

lemma contDiff_D2 :
    ContDiff ℝ 1 fun x : (ℝ × ℝ) × E3 => fderiv ℝ (fderiv ℝ (ΨF x.1)) x.2 := by
  have he : (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => fderiv ℝ (ΨF x.1) w) =
      (fun x : (ℝ × ℝ) × E3 => fderiv ℝ (ΨF x.1) x.2) ∘
        fun p : ((ℝ × ℝ) × E3) × E3 => ((p.1.1, p.2) : (ℝ × ℝ) × E3) := by
    funext p; rfl
  have h : ContDiff ℝ 2
      (Function.uncurry fun (x : (ℝ × ℝ) × E3) (w : E3) => fderiv ℝ (ΨF x.1) w) := by
    rw [he]; exact contDiff_D1.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact ContDiff.fderiv (m := 2) (n := 1) h contDiff_snd (by norm_num)
/-- The box `|w₀| ≤ W₀`, `|y| ≤ Y_max` in chart coordinates. -/
def wBox (W0 Ymax : ℝ) : Set E3 := {w | |w 0| ≤ W0 ∧ ynorm w ≤ Ymax}

lemma isCompact_wBox (W0 Ymax : ℝ) : IsCompact (wBox W0 Ymax) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le ((contDiff_coord (n := 0) 0).continuous.abs) continuous_const).inter
      (isClosed_le continuous_ynorm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := |W0| + 2 * |Ymax|)).subset ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h1, h2⟩ := abs_coord_le_ynorm w
    have hy : ynorm w ≤ |Ymax| := hw.2.trans (le_abs_self _)
    have h0 : |w 0| ≤ |W0| := hw.1.trans (le_abs_self _)
    have hn : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
      have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have hpos : 0 ≤ |w 0| + |w 1| + |w 2| := by positivity
      by_contra hc
      have hc := not_le.1 hc
      nlinarith [sq_abs (w 0), sq_abs (w 1), sq_abs (w 2), abs_nonneg (w 0),
        abs_nonneg (w 1), abs_nonneg (w 2), norm_nonneg w]
    linarith

/-- **`refSet` lies in one box for the whole class**: `|w₀| ≤ |log(1 - η₀/s₋)| + |log(1 + X/s₋)|`,
`s₋ = (1 + d₋) r₋`, for every `r ≥ r₋`, `d ≥ d₋`. -/
lemma refSet_subset_wBox {rlo dlo η₀ X Ymax r d : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) (hr : rlo ≤ r) (hd : dlo ≤ d) :
    refSet r d η₀ X Ymax ⊆ wBox (|Real.log (1 - η₀ / ((1 + dlo) * rlo))| +
      |Real.log (1 + X / ((1 + dlo) * rlo))|) Ymax := by
  intro w hw
  set sl := (1 + dlo) * rlo
  have hsl : 0 < sl := by positivity
  have hsle : sl ≤ s₀ r d 0 := by simp only [s₀, sl]; nlinarith
  have hs : 0 < s₀ r d 0 := hsl.trans_le hsle
  have hη' : η₀ < s₀ r d 0 := hη.trans_le hsle
  obtain ⟨hl, hu⟩ := w0_mem_refSet hs hη' hw
  have hpl : 0 < 1 - η₀ / sl := by rw [sub_pos, div_lt_one hsl]; exact hη
  have hq1 : η₀ / s₀ r d 0 ≤ η₀ / sl := div_le_div_of_nonneg_left hη0 hsl hsle
  have hq2 : X / s₀ r d 0 ≤ X / sl := div_le_div_of_nonneg_left hX hsl hsle
  have hl' : Real.log (1 - η₀ / sl) ≤ w 0 :=
    (Real.log_le_log hpl (by linarith)).trans hl
  have hu' : w 0 ≤ Real.log (1 + X / sl) :=
    hu.trans (Real.log_le_log (by positivity) (by linarith))
  refine ⟨?_, hw.2.2⟩
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (1 - η₀ / sl)), abs_nonneg (Real.log (1 + X / sl))]
  · linarith [le_abs_self (Real.log (1 + X / sl)), abs_nonneg (Real.log (1 - η₀ / sl))]

/-- **`D₁, D₂, σ` uniform over a compact set of `(r, d, w)`** with `r > 0`, `d ≥ 0`. -/
theorem exists_chartGeom {K : Set ((ℝ × ℝ) × E3)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, 0 < x.1.1 ∧ 0 ≤ x.1.2) :
    ∃ D1 D2 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 < σ ∧ ∀ x ∈ K,
      (∀ a, ‖fderiv ℝ (ΨF x.1) x.2 a‖ ≤ D1 * ‖a‖) ∧
      (∀ c a, ‖fderiv ℝ (fderiv ℝ (ΨF x.1)) x.2 c a‖ ≤ D2 * ‖c‖ * ‖a‖) ∧
      (∀ a, σ * ‖a‖ ≤ ‖fderiv ℝ (ΨF x.1) x.2 a‖) := by
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn contDiff_D1.continuous.norm.continuousOn
  have hf2 : Continuous fun p : (((ℝ × ℝ) × E3) × E3) × E3 =>
      ‖fderiv ℝ (fderiv ℝ (ΨF p.1.1.1)) p.1.1.2 p.1.2 p.2‖ :=
    (((contDiff_D2.continuous.comp (continuous_fst.comp continuous_fst)).clm_apply
      (continuous_snd.comp continuous_fst)).clm_apply continuous_snd).norm
  obtain ⟨C2, hC2⟩ := ((hK.prod (isCompact_sphere (0 : E3) 1)).prod
    (isCompact_sphere (0 : E3) 1)).exists_bound_of_continuousOn hf2.continuousOn
  set S := K ×ˢ Metric.sphere (0 : E3) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hf : Continuous fun p : ((ℝ × ℝ) × E3) × E3 => ‖fderiv ℝ (ΨF p.1.1) p.1.2 p.2‖ :=
    ((contDiff_D1.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  have hσ : ∃ σ > 0, ∀ p ∈ S, σ ≤ ‖fderiv ℝ (ΨF p.1.1) p.1.2 p.2‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h hf.continuousOn
    refine ⟨_, ?_, fun q hq => hmin hq⟩
    obtain ⟨hpK, hpv⟩ := hp
    obtain ⟨hr, hd⟩ := hpos _ hpK
    have hs : 0 < s₀ p.1.1.1 p.1.1.2 0 := by simp only [s₀]; nlinarith
    refine norm_pos_iff.2 fun h0 => ?_
    have := fderiv_Ψ_injective (O := LinearIsometryEquiv.refl ℝ E3) hs p.1.2 h0
    rw [mem_sphere_zero_iff_norm] at hpv
    simp [this] at hpv
  obtain ⟨σ, hσ0, hσ⟩ := hσ
  refine ⟨max C1 0, max C2 0, σ, le_max_right _ _, le_max_right _ _, hσ0,
    fun x hx => ⟨?_, ?_, ?_⟩⟩
  · intro a
    refine ((fderiv ℝ (ΨF x.1) x.2).le_opNorm a).trans ?_
    have := hC1 x hx
    rw [norm_norm] at this
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (norm_nonneg _)
  · intro c a
    set Q := fderiv ℝ (fderiv ℝ (ΨF x.1)) x.2
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hnc : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    set uc := ‖c‖⁻¹ • c
    set ua := ‖a‖⁻¹ • a
    have huc : uc ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnc.ne']
    have hua : ua ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    have h := hC2 ((x, uc), ua) ⟨⟨hx, huc⟩, hua⟩
    rw [norm_norm] at h
    have hq : ‖Q uc ua‖ = ‖c‖⁻¹ * ‖a‖⁻¹ * ‖Q c a‖ := by
      simp only [uc, ua, map_smul, smul_apply, norm_smul, norm_inv, norm_norm]
      ring
    have heq : ‖Q c a‖ = ‖c‖ * ‖a‖ * ‖Q uc ua‖ := by
      rw [hq]; field_simp
    rw [heq]
    have : ‖Q uc ua‖ ≤ max C2 0 := h.trans (le_max_left _ _)
    nlinarith [mul_nonneg hnc.le hna.le]
  · intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    set u := ‖a‖⁻¹ • a
    have hu : u ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h := hσ (x, u) ⟨hx, hu⟩
    have hq : ‖fderiv ℝ (ΨF x.1) x.2 u‖ = ‖a‖⁻¹ * ‖fderiv ℝ (ΨF x.1) x.2 a‖ := by
      simp only [u, map_smul, norm_smul, norm_inv, norm_norm]
    calc σ * ‖a‖ ≤ ‖fderiv ℝ (ΨF x.1) x.2 u‖ * ‖a‖ := mul_le_mul_of_nonneg_right h hn.le
      _ = ‖fderiv ℝ (ΨF x.1) x.2 a‖ := by rw [hq]; field_simp

/-- `D Ψ_O = O ∘ D Ψ_id`. -/
lemma fderiv_Ψ_O (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (w : E3) :
    fderiv ℝ (Ψ O r d η) w =
      (O.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp
        (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η) w) := by
  have h : Ψ O r d η = O ∘ Ψ (LinearIsometryEquiv.refl ℝ E3) r d η :=
    funext fun w => Ψ_eq_O O r d η w
  rw [h, LinearIsometryEquiv.comp_fderiv]

/-- `D² Ψ_O (c, a) = O (D² Ψ_id (c, a))`. -/
lemma fderiv_fderiv_Ψ_O (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (w c a : E3) :
    fderiv ℝ (fderiv ℝ (Ψ O r d η)) w c a =
      O (fderiv ℝ (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η)) w c a) := by
  have h : fderiv ℝ (Ψ O r d η) = fun z =>
      (O.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp
        (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η) z) :=
    funext fun z => fderiv_Ψ_O O r d η z
  have hD : DifferentiableAt ℝ (fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d η)) w :=
    ((contDiff_Ψ (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) w
  have hh := (hasFDerivAt_const (O.toContinuousLinearEquiv : E3 →L[ℝ] E3) w).clm_comp
    hD.hasFDerivAt
  rw [h, hh.fderiv]
  simp

end Geom


/-! ## `C_ref` over the class -/

/-- **`C_ref` explicit over the class.** There are chart constants `D₁, D₂ ≥ 0`, `σ > 0`,
depending only on `r₋, r₊, d₋, d₊, η₀, X, Y_max`, such that for EVERY rotation `O`, level
`r ∈ [r₋, r₊]`, `d ∈ [d₋, d₊]` and EVERY `C¹` metric `G`, at every `w ∈ refSet` where
`|G| ≤ B`, `|DG| ≤ B` and `G ≥ c_G` at `Ψ w`, the reference chart's Christoffel symbols obey
`|Γ^m_{ij}(w)| ≤ C_ref = 3 (c_G σ²)⁻¹ (3/2)(B D₁³ + 2 B D₁ D₂)`. -/
theorem exists_Cref_class {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 1 G → ∀ w ∈ refSet r d η₀ X Ymax,
        (∀ x y, |G (Ψ O r d 0 w) x y| ≤ B * ‖x‖ * ‖y‖) →
        (∀ v x y, |fderiv ℝ G (Ψ O r d 0 w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d 0 w) x x) →
        ∀ m i j, |chr (pullMetric O r d 0 G) w m i j| ≤
          3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * (B * D1 ^ 3 + 2 * B * D1 * D2))) := by
  set W0 := |Real.log (1 - η₀ / ((1 + dlo) * rlo))| + |Real.log (1 + X / ((1 + dlo) * rlo))|
  set K : Set ((ℝ × ℝ) × E3) := (Icc rlo rhi ×ˢ Icc dlo dhi) ×ˢ wBox W0 Ymax
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_wBox W0 Ymax)
  have hpos : ∀ x ∈ K, 0 < x.1.1 ∧ 0 ≤ x.1.2 := fun x hx =>
    ⟨hrlo.trans_le hx.1.1.1, hdlo.trans hx.1.2.1⟩
  obtain ⟨D1, D2, σ, hD1, hD2, hσ, hgeo⟩ := exists_chartGeom hK hpos
  refine ⟨D1, D2, σ, hD1, hD2, hσ, fun {B cG} hB hcG O r d hr hd G hG w hw hG0 hG1 hGc m i j => ?_⟩
  have hx : ((r, d), w) ∈ K :=
    ⟨⟨hr, hd⟩, refSet_subset_wBox hrlo hdlo hη0 hη hX hr.1 hd.1 hw⟩
  obtain ⟨g1, g2, g3⟩ := hgeo _ hx
  have hF : fderiv ℝ (ΨF (r, d)) = fderiv ℝ (Ψ (LinearIsometryEquiv.refl ℝ E3) r d 0) := rfl
  have hP1 : ∀ a, ‖fderiv ℝ (Ψ O r d 0) w a‖ ≤ D1 * ‖a‖ := fun a => by
    rw [fderiv_Ψ_O]
    simpa [hF] using g1 a
  have hP2 : ∀ c a, ‖fderiv ℝ (fderiv ℝ (Ψ O r d 0)) w c a‖ ≤ D2 * ‖c‖ * ‖a‖ := fun c a => by
    rw [fderiv_fderiv_Ψ_O, LinearIsometryEquiv.norm_map]
    simpa [hF] using g2 c a
  have hPσ : ∀ a, σ * ‖a‖ ≤ ‖fderiv ℝ (Ψ O r d 0) w a‖ := fun a => by
    rw [fderiv_Ψ_O]
    simpa [hF] using g3 a
  exact abs_chr_le (hG.differentiable one_ne_zero _)
    ((contDiff_pullMetric (O := O) (r := r) (d := d) (η := 0) hG).differentiable one_ne_zero w)
    hcG hσ hB hD1 hD2 hG0 hG1 hGc hP1 hP2 hPσ m i j


/-- **`Γ_B` explicit over the class** (what 5d's `ChartClassBounds` cites): with `D₁, D₂, σ` of
`exists_Cref_class`, every chart of the class with height `η ∈ [0, η₀]` and every `C¹` metric
with `|G|, |DG| ≤ B`, `G ≥ c_G` on the reference image `Ψ_O(refSet)` has
`|Γs| ≤ 2X + ((1 + d₊) r₊ + X) C_ref` at `0 ≤ x ≤ X`, `|y| ≤ Y_max`. -/
theorem exists_Γs_le_class {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 1 G →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x y, |G (Ψ O r d 0 w) x y| ≤ B * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ v x y,
          |fderiv ℝ G (Ψ O r d 0 w) v x y| ≤ B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x, cG * ‖x‖ ^ 2 ≤ G (Ψ O r d 0 w) x x) →
        ∀ η, 0 ≤ η → η ≤ η₀ → ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X →
          ynorm w ≤ Ymax → ∀ k i j,
          |(Γp r d η (pullMetric O r d η G) w k i j +
            Γp r d η (pullMetric O r d η G) w k j i) / 2| ≤
            2 * X + ((1 + dhi) * rhi + X) *
              (3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * (B * D1 ^ 3 + 2 * B * D1 * D2)))) := by
  obtain ⟨D1, D2, σ, hD1, hD2, hσ, h⟩ := exists_Cref_class (dhi := dhi) (rhi := rhi)
    (Ymax := Ymax) hrlo hdlo hη0 hη hX
  refine ⟨D1, D2, σ, hD1, hD2, hσ, fun {B cG} hB hcG O r d hr hd G hG hG0 hG1 hGc η hηn hηη w
    hx hxX hy k i j => ?_⟩
  set Cref := 3 * ((cG * σ ^ 2)⁻¹ * (3 / 2 * (B * D1 ^ 3 + 2 * B * D1 * D2)))
  have hC0 : 0 ≤ Cref := by positivity
  have hr0 : 0 < r := hrlo.trans_le hr.1
  have hd0 : 0 ≤ d := hdlo.trans hd.1
  have hs : 0 < s₀ r d η := by
    simp only [s₀]; nlinarith [hr.1, hd.1]
  have hb := Γs_le_uniform (O := O) (G := G) hr0 hd0 hηn hηη hs hC0
    (fun w' hw' m a b => h hB hcG O r d hr hd G hG w' hw' (hG0 w' hw') (hG1 w' hw')
      (hGc w' hw') m a b) hx hxX hy k i j
  refine hb.trans ?_
  have : (1 + d) * r ≤ (1 + dhi) * rhi := by nlinarith [hr.2, hd.2]
  nlinarith

end MathlibExt.Analysis.Scattering.UniformChartConstantsClass3D

end
