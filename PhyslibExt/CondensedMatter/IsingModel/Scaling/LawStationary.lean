/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealResum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily

/-!
# Stationarity on the Limit Law: Real Translations of the Moments

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "translate the whole configuration by `hA` and average over `A` against
`ρ`. Stationarity leaves the answer unchanged."

The offsets `A` are real, while a countable test family carries only countably many shifts (the
group of `ContinuumLawFamily` has rational translations only). So stationarity is taken on the
limit moments `isingMoment`, where every real translation acts
(`IsMomentLimit.translate_invariant`, rung T3), and the law reaches those moments through its mixed
moments (`integral_prod_eval`) and sup-norm continuity of the moments in the tests
(`latticeMoment_sub_le`).

* `isingMoment_congr_radius`: the limit moment does not depend on the box radii once the tests fit
  in the boxes;
* `isingMoment_translate`: **real-translation invariance** of `isingMoment`, box radii free;
* `isingMoment_sub_le`, `tendsto_isingMoment_of_unif`: the uniform sup-norm Lipschitz bound in the
  limit, and convergence of the limit moments under uniform convergence of the tests;
* `triForm_monoFun`: for family monomials, `𝔼[W⁻(Θω) Blk(ω) W⁺(τω)]` (the form `triForm` of
  `LawRealResum`) is the limit moment of the index list `θ ∘ jm ++ jb ++ σ ∘ jp` (`slabIdx`);
* `SlabApprox`, `triForm_eq_isingMoment_of_approx`: if the three factors are `Lᵖ` limits of family
  monomials whose tests converge uniformly to fixed tests `G`, the form is the limit moment of `G`.

These are the stationarity and law-moment inputs of the separated-block identity of `sec:odd`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawPairing

open Filter Topology MeasureTheory Finset
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law

variable {d : ℕ}

/-! ## Real translations of the limit moments -/

section Moments

/-- **The limit moment does not depend on the box radii** once every test fits in its box. -/
theorem isingMoment_congr_radius [MomentScales d] (hd : 2 < d) {k : ℕ} {A A' : Fin k → ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) (hA : ∀ i, 1 ≤ A i)
    (hA' : ∀ i, 1 ≤ A' i) (hs : ∀ i, SupportedIn (A i : ℝ) (f i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) (f i)) :
    isingMoment hd k A f = isingMoment hd k A' f := by
  have h1 := tendsto_isingMoment hd hf hA
  have h2 := tendsto_isingMoment hd hf hA'
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [(tendsto_isingSubseq hd).eventually_ge_atTop 1] with n hn
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact prod_congr rfl fun i _ => latticeField_eq_of_supp hn (hs' i) (hs i) ω

/-- **Real-translation invariance of the limit moments** (Qiu `sec:odd`, stationarity), with box
radii chosen freely on both sides: tests supported in `[-B, B]^d`, any real shift `y` with
`|y_j| ≤ C`. -/
theorem isingMoment_translate [MomentScales d] (hd : 2 < d) {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsupp : ∀ i, SupportedIn B (f i)) (y : Fin d → ℝ) (hy : ∀ j, |y j| ≤ C)
    {A A' : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i)
    (hs : ∀ i, SupportedIn (A i : ℝ) (f i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) (fun z => f i (z - y))) :
    isingMoment hd k A' (fun i z => f i (z - y)) = isingMoment hd k A f := by
  set R : Fin k → ℕ := fun i => A i + ⌈B + C⌉₊ + 1 with hR
  have hRB : ∀ i, B + C + 1 ≤ (R i : ℝ) := fun i => by
    simp only [hR]
    push_cast
    have := Nat.le_ceil (B + C)
    have : (0 : ℝ) ≤ A i := Nat.cast_nonneg _
    linarith
  have hR1 : ∀ i, 1 ≤ R i := fun i => by simp only [hR]; omega
  have hfy : ∀ i, Continuous (fun z => f i (z - y)) := fun i =>
    (hf i).comp (continuous_id.sub continuous_const)
  have hsR : ∀ i, SupportedIn (R i : ℝ) (f i) := fun i =>
    (hsupp i).mono (by linarith [hRB i])
  have hsyR : ∀ i, SupportedIn (R i : ℝ) (fun z => f i (z - y)) := fun i z hz j => by
    have h := hsupp i _ hz j
    simp only [Pi.sub_apply] at h
    have h2 := abs_sub_abs_le_abs_sub (z j) (y j)
    linarith [hy j, hRB i]
  rw [isingMoment_congr_radius hd hfy hA' hR1 hs' hsyR,
    IsMomentLimit.translate_invariant hd (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd)
      R f hf hB hC hsupp y hy hRB,
    isingMoment_congr_radius hd hf hR1 hA hsR hs]

/-- **Sup-norm Lipschitz bound for the limit moments** (`latticeMoment_sub_le` in the limit). -/
theorem isingMoment_sub_le [MomentScales d] (hd : 2 < d) {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i)
    {f g : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    {M ε : ℝ} (hε : 0 < ε) (hfM : ∀ i y, |f i y| ≤ M) (hgM : ∀ i y, |g i y| ≤ M)
    (hfg : ∀ i y, |f i y - g i y| ≤ ε) :
    |isingMoment hd k A f - isingMoment hd k A g| ≤ momentLipConst d k A M * ε := by
  have h := ((tendsto_isingMoment hd hf hA).sub (tendsto_isingMoment hd hg hA)).abs
  refine le_of_tendsto h ?_
  filter_upwards [(tendsto_isingSubseq hd).eventually_ge_atTop 2] with n hn
  exact latticeMoment_sub_le hd hn A f g hε hfM hgM hfg

/-- Uniform convergence of the tests (common bound, common radii) gives convergence of the limit
moments. -/
theorem tendsto_isingMoment_of_unif [MomentScales d]
    (hd : 2 < d) {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i)
    {F : ℕ → Fin k → (Fin d → ℝ) → ℝ} {G : Fin k → (Fin d → ℝ) → ℝ}
    (hF : ∀ n i, Continuous (F n i)) (hG : ∀ i, Continuous (G i)) {M : ℝ}
    (hFM : ∀ n i y, |F n i y| ≤ M) (hGM : ∀ i y, |G i y| ≤ M)
    (hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i y, |F n i y - G i y| ≤ ε) :
    Tendsto (fun n => isingMoment hd k A (F n)) atTop (𝓝 (isingMoment hd k A G)) := by
  set K := momentLipConst d k A M
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK1 : 0 < |K| + 1 := by positivity
  set η := ε / (|K| + 1) with hηdef
  have hη : 0 < η := div_pos hε hK1
  filter_upwards [hunif η hη] with n hn
  rw [Real.dist_eq]
  calc |isingMoment hd k A (F n) - isingMoment hd k A G| ≤ K * η :=
        isingMoment_sub_le hd A hA (hF n) hG hη (hFM n) hGM hn
    _ ≤ |K| * η := mul_le_mul_of_nonneg_right (le_abs_self K) hη.le
    _ < (|K| + 1) * η := by nlinarith
    _ = ε := by rw [hηdef]; field_simp

end Moments

/-! ## Step 1: the form across the slab on the law is a limit moment -/

section Monomial

variable [MomentScales d]

variable (T : TestFamily d) (hd : 2 < d) (θ σ : ℕ → ℕ)
  (hΘ : MeasurePreserving (lawRefl θ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))
  (hτ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd))

/-- The index list of the product `W⁻(Θω) Blk(ω) W⁺(τω)` across the slab:
`θ ∘ jm ++ jb ++ σ ∘ jp`. -/
def slabIdx {k₁ k₂ k₃ : ℕ} (jm : Fin k₁ → ℕ) (jb : Fin k₂ → ℕ) (jp : Fin k₃ → ℕ) :
    Fin (k₁ + (k₂ + k₃)) → ℕ :=
  Fin.append (fun i => θ (jm i)) (Fin.append jb fun i => σ (jp i))

/-- **The form across the slab of three family monomials is a limit moment**:
`𝔼[∏ x_{jm}(Θω) ∏ x_{jb}(ω) ∏ x_{jp}(τω)] = M(θ ∘ jm ++ jb ++ σ ∘ jp)`. -/
theorem triForm_monoFun {k₁ k₂ k₃ : ℕ} (jm : Fin k₁ → ℕ) (jb : Fin k₂ → ℕ) (jp : Fin k₃ → ℕ)
    {f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    (hf : (f : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun jm)
    (hg : (g : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun jb)
    (hh : (h : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun jp) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ f h g =
      (isingMoment hd _ (fun i => T.A (slabIdx θ σ jm jb jp i))
        (fun i => T.f (slabIdx θ σ jm jb jp i)) : ℂ) := by
  rw [triForm_apply, ← integral_prod_eval T hd, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hΘ.quasiMeasurePreserving.ae_eq_comp hf, hg,
    hτ.quasiMeasurePreserving.ae_eq_comp hh] with ω h1 h2 h3
  simp only [Function.comp_apply] at h1 h3
  rw [h1, h2, h3]
  simp only [monoFun, lawRefl, slabIdx, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  push_cast
  ring

/-- **`Lᵖ` approximation data across the slab**: the three factors `f, h ∈ L⁴`, `g ∈ L²` are
limits of family monomials `[x_{jm n}]`, `[x_{jp n}]`, `[x_{jb n}]`, and the tests of the
concatenated index list (`slabIdx`) converge uniformly to fixed tests `G`, with common box radii
`R` and a common sup bound. -/
structure SlabApprox {k₁ k₂ k₃ : ℕ} (f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)))
    (g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)))
    (G : Fin (k₁ + (k₂ + k₃)) → (Fin d → ℝ) → ℝ) (R : Fin (k₁ + (k₂ + k₃)) → ℕ) where
  /-- The monomials approximating `f`. -/
  jm : ℕ → Fin k₁ → ℕ
  /-- The monomials approximating `g`. -/
  jb : ℕ → Fin k₂ → ℕ
  /-- The monomials approximating `h`. -/
  jp : ℕ → Fin k₃ → ℕ
  /-- Their classes. -/
  um : ℕ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))
  wb : ℕ → Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))
  vp : ℕ → Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))
  hum : ∀ n, (um n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun (jm n)
  hwb : ∀ n, (wb n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun (jb n)
  hvp : ∀ n, (vp n : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] monoFun (jp n)
  lim_m : Tendsto um atTop (𝓝 f)
  lim_b : Tendsto wb atTop (𝓝 g)
  lim_p : Tendsto vp atTop (𝓝 h)
  /-- The family tests fit in their own boxes and in the common boxes `R`. -/
  supp_own : ∀ n i, SupportedIn (T.A (slabIdx θ σ (jm n) (jb n) (jp n) i) : ℝ)
    (T.f (slabIdx θ σ (jm n) (jb n) (jp n) i))
  supp_R : ∀ n i, SupportedIn (R i : ℝ) (T.f (slabIdx θ σ (jm n) (jb n) (jp n) i))
  /-- A common sup bound. -/
  Mb : ℝ
  bound : ∀ n i z, |T.f (slabIdx θ σ (jm n) (jb n) (jp n) i) z| ≤ Mb
  /-- Uniform convergence of the tests to `G`. -/
  unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i z,
    |T.f (slabIdx θ σ (jm n) (jb n) (jp n) i) z - G i z| ≤ ε

/-- **Step 1** (Qiu `sec:odd`, linearity a.e. of the smeared field + law moments): with
`Lᵖ` approximation data, the form across the slab is the limit moment of the limiting tests `G`. -/
theorem triForm_eq_isingMoment_of_approx {k₁ k₂ k₃ : ℕ}
    {f h : Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ))}
    {g : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))}
    {G : Fin (k₁ + (k₂ + k₃)) → (Fin d → ℝ) → ℝ} {R : Fin (k₁ + (k₂ + k₃)) → ℕ}
    (S : SlabApprox T hd θ σ f h g G R) (hG : ∀ i, Continuous (G i)) (hR : ∀ i, 1 ≤ R i)
    (hGM : ∀ i z, |G i z| ≤ S.Mb) :
    triForm (lawRefl θ) (lawRefl σ) hΘ hτ f h g = (isingMoment hd _ R G : ℂ) := by
  have h0 : Tendsto (fun n => triForm (lawRefl θ) (lawRefl σ) hΘ hτ (S.um n)) atTop
      (𝓝 (triForm (lawRefl θ) (lawRefl σ) hΘ hτ f)) :=
    ((triForm (lawRefl θ) (lawRefl σ) hΘ hτ).continuous.tendsto f).comp S.lim_m
  have hev1 : Continuous fun p : (Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) →L[ℂ]
      Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) →L[ℂ] ℂ) ×
      Lp ℂ 4 (isingLaw T hd : Measure (ℕ → ℝ)) => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  have h1' := (hev1.tendsto (triForm (lawRefl θ) (lawRefl σ) hΘ hτ f, h)).comp
    (h0.prodMk_nhds S.lim_p)
  simp only [Function.comp_def] at h1'
  have hev : Continuous fun p : (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) →L[ℂ] ℂ) ×
      Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) => p.1 p.2 :=
    isBoundedBilinearMap_apply.continuous
  have h2 := (hev.tendsto (triForm (lawRefl θ) (lawRefl σ) hΘ hτ f h, g)).comp
    (h1'.prodMk_nhds S.lim_b)
  simp only [Function.comp_def] at h2
  have hterm : ∀ n, triForm (lawRefl θ) (lawRefl σ) hΘ hτ (S.um n) (S.vp n) (S.wb n) =
      (isingMoment hd _ R (fun i => T.f (slabIdx θ σ (S.jm n) (S.jb n) (S.jp n) i)) : ℂ) :=
    fun n => by
      rw [triForm_monoFun T hd θ σ hΘ hτ _ _ _ (S.hum n) (S.hwb n) (S.hvp n)]
      exact congrArg (fun r : ℝ => (r : ℂ)) (isingMoment_congr_radius hd (fun i => T.cont _)
        (fun i => T.one_le _) hR (S.supp_own n) (S.supp_R n))
  have h3 : Tendsto (fun n => isingMoment hd _ R
      (fun i => T.f (slabIdx θ σ (S.jm n) (S.jb n) (S.jp n) i))) atTop
      (𝓝 (isingMoment hd _ R G)) :=
    tendsto_isingMoment_of_unif hd R hR (fun n i => T.cont _) hG S.bound hGM S.unif
  have h4 := (Complex.continuous_ofReal.tendsto _).comp h3
  simp only [Function.comp_def] at h4
  simp only [hterm] at h2
  exact tendsto_nhds_unique h2 h4

end Monomial

end StatMech.Ising.Scaling.LawPairing
