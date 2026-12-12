/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

/-!
# A maximum principle for backward parabolic equations on `ℝᵈ`

Pointwise tools for the uniqueness of the mean field game system
(`MathlibExt.GameTheory.MeanFieldGameSystem`): at a maximum of a function that is `C²` in space
and differentiable in time *separately* (the regularity granted by `IsMFGClassicalSolution`),
the first space derivatives vanish, the pure second space derivatives are `≤ 0`, and a right
maximum in time forces `∂ₜ ≤ 0`. With the barrier `e^{λ(T-t)}(1 + |x|²)` this gives the weak
maximum principle on the unbounded domain `ℝᵈ × [0, T]` for bounded solutions.

## Main results

* `le_zero_of_backward_le`: `-∂ₜw - Δw + b · ∇w ≤ 0`, `w(·, T) ≤ 0`, `w` bounded above and `b`
  bounded imply `w ≤ 0`.
* `eq_zero_of_backward_eq`: the corresponding uniqueness for `-∂ₜw - Δw + b · ∇w = 0`.

## References

* P. Cardaliaguet, *Notes on Mean Field Games*, 2013, proof of Theorem 3.6 (the comparison step
  for the Hamilton–Jacobi equation once the measures agree).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.4 (weak maximum principle, with
  the barrier trick for unbounded domains as in §2.3.3).
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

/-- One-dimensional second-derivative test: at a local maximum, `g'' ≤ 0`. -/
theorem deriv2_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {c x : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' c x) (hmax : IsLocalMax g x) :
    c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h0 : g' x = 0 := hmax.hasDerivAt_eq_zero (hg x)
  -- `g'(s) > 0` for `s` slightly to the right of `x`
  have hslope := hg'.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (g' (x + t) - g' x) :=
    hslope.eventually (lt_mem_nhds hc)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' (x + t) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    rw [h0, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, 0 < g' (x + t) := by
    rcases Metric.mem_nhdsWithin_iff.mp hpos with ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun t ht => hsub ⟨?_, ht.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  -- so `g` is strictly larger at `x + t` for small `t > 0`
  have hmax' := hmax
  rcases Metric.eventually_nhds_iff.mp hmax' with ⟨η, hη, hloc⟩
  set t := min (δ / 2) (η / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htη : t < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + t)
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  have hξpos : 0 < g' ξ := by
    have := hδ (ξ - x) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    simpa using this
  have hle : g (x + t) ≤ g x := hloc (by
    rw [Real.dist_eq, show x + t - x = t by ring, abs_of_pos ht0]; exact htη)
  rw [hξeq] at hξpos
  have : 0 < g (x + t) - g x := by
    have hden : 0 < x + t - x := by linarith
    exact (div_pos_iff_of_pos_right hden).mp hξpos
  linarith


/-- A right-sided maximum forces a nonpositive derivative. -/
theorem deriv_nonpos_of_right_max {h : ℝ → ℝ} {c t η : ℝ} (hd : HasDerivAt h c t) (hη : 0 < η)
    (hle : ∀ s ∈ Ioo (0 : ℝ) η, h (t + s) ≤ h t) : c ≤ 0 := by
  have hslope := hd.tendsto_slope_zero_right
  refine le_of_tendsto hslope ?_
  have hmem : Ioo (0 : ℝ) η ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hη
  filter_upwards [hmem] with s hs
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le) (by linarith [hle s hs])

variable {d : ℕ}

/-- The squared Euclidean norm `∑ⱼ xⱼ²` on `Fin d → ℝ`. -/
noncomputable def sqn (x : Fin d → ℝ) : ℝ := ∑ j, x j ^ 2

theorem hasFDerivAt_sqn (x : Fin d → ℝ) :
    HasFDerivAt (sqn (d := d))
      (∑ j, (2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
  unfold sqn
  apply HasFDerivAt.fun_sum
  intro j _
  have := (hasFDerivAt_apply (𝕜 := ℝ) j x).pow 2
  simpa [pow_one] using this

theorem contDiff_sqn {n : WithTop ℕ∞} : ContDiff ℝ n (sqn (d := d)) := by
  unfold sqn
  fun_prop

theorem continuous_sqn : Continuous (sqn (d := d)) := (contDiff_sqn (n := 0)).continuous

theorem sqn_nonneg (x : Fin d → ℝ) : 0 ≤ sqn x :=
  Finset.sum_nonneg fun j _ => sq_nonneg (x j)

theorem sq_le_sqn (x : Fin d → ℝ) (i : Fin d) : x i ^ 2 ≤ sqn x :=
  Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem pderiv_sqn (i : Fin d) (x : Fin d → ℝ) : pderiv i sqn x = 2 * x i := by
  simp [pderiv, (hasFDerivAt_sqn x).fderiv, Pi.single_apply]

theorem pderiv_sub' {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp [pderiv, fderiv_fun_sub hf hg]

theorem pderiv_const_mul' {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  simp [pderiv, fderiv_const_mul hf]

theorem pderiv_coord (i : Fin d) (x : Fin d → ℝ) : pderiv i (fun y => y i) x = 1 := by
  simp [pderiv, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]

/-- At a global maximum of a `C²` function, every pure second partial derivative is `≤ 0`. -/
theorem pderiv_pderiv_nonpos_of_isMaxOn {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : ContDiff ℝ 2 f) (hmax : ∀ y, f y ≤ f x) : pderiv i (pderiv i f) x ≤ 0 := by
  set e : Fin d → ℝ := Pi.single i 1
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hpf : ContDiff ℝ 1 (pderiv i f) := by
    have : ContDiff ℝ 1 (fun y => fderiv ℝ f y) := hf.fderiv_right (by norm_num)
    exact this.clm_apply contDiff_const
  have hpf1 : Differentiable ℝ (pderiv i f) := hpf.differentiable (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e) e s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  refine deriv2_nonpos_of_isLocalMax (g := fun s => f (x + s • e))
    (g' := fun s => pderiv i f (x + s • e)) (x := 0) ?_ ?_ ?_
  · intro s
    exact (hf1 _).hasFDerivAt.comp_hasDerivAt s (hline s)
  · have := (hpf1 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
    rw [zero_smul, add_zero] at this
    exact this
  · exact Filter.Eventually.of_forall fun s => by simpa using hmax (x + s • e)


theorem pderiv_one_add_sqn (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (fun y => 1 + sqn y) x = 2 * x i := by
  rw [← pderiv_sqn i x]
  simp [pderiv, fderiv_const_add]

/-- Finding an interior time with a positive value, from a positive value on `[0, T)`. -/
theorem exists_Ioo_pos {g : ℝ → ℝ} {T t₀ : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (ht₀ : t₀ ∈ Icc 0 T) (hT : g T ≤ 0) (hpos : 0 < g t₀) : ∃ t₁ ∈ Ioo 0 T, 0 < g t₁ := by
  have hne : t₀ ≠ T := by rintro rfl; linarith
  have hlt : t₀ < T := lt_of_le_of_ne ht₀.2 hne
  rcases eq_or_lt_of_le ht₀.1 with h0 | h0
  · subst h0
    have hcw := hg 0 ht₀
    rcases Metric.continuousWithinAt_iff.mp hcw (g 0) hpos with ⟨δ, hδ, hball⟩
    set t := min (δ / 2) (T / 2)
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htT : t < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨t, ⟨ht0, htT⟩, ?_⟩
    have := hball ⟨ht0.le, htT.le⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).1
    linarith
  · exact ⟨t₀, ⟨h0, hlt⟩, hpos⟩

/-- **Weak maximum principle for a backward parabolic inequality on `ℝᵈ × [0, T]`.**
If `w` is continuous on `ℝᵈ × [0, T]`, bounded above, `C²` in space and differentiable in time
on `ℝᵈ × (0, T)` (separately), satisfies `-∂ₜw - Δw + b · ∇w ≤ 0` there with a bounded drift `b`,
and `w(·, T) ≤ 0`, then `w ≤ 0` on `ℝᵈ × [0, T]`. The proof only uses derivatives at the maximum
point of `w - ε e^{λ(T-t)}(1 + |x|²)`. -/
theorem le_zero_of_backward_le {w : (Fin d → ℝ) → ℝ → ℝ} {b : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {T B M : ℝ} (hB : 0 ≤ B)
    (hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 T))
    (hM : ∀ x, ∀ t ∈ Icc 0 T, w x t ≤ M)
    (hx : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => w x t))
    (ht : ∀ x, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (w x) t)
    (hb : ∀ x, ∀ t ∈ Ioo 0 T, ∀ i, |b x t i| ≤ B)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, -deriv (w x) t - divergence (grad fun y => w y t) x +
      ∑ i, b x t i * grad (fun y => w y t) x i ≤ 0)
    (hT : ∀ x, w x T ≤ 0) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t ≤ 0 := by
  intro x₀ t₀ ht₀
  by_contra hcon
  push Not at hcon
  -- an interior time `t₁` with `w x₀ t₁ > 0`
  have hgc : ContinuousOn (fun t => w x₀ t) (Icc 0 T) :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
  obtain ⟨t₁, ht₁, hpos⟩ := exists_Ioo_pos hgc ht₀ (hT x₀) hcon
  -- the barrier
  set D : ℝ := (d : ℝ)
  set lam : ℝ := 2 * D + B * D + B + 1
  set φ : (Fin d → ℝ) → ℝ → ℝ := fun x t => Real.exp (lam * (T - t)) * (1 + sqn x)
  have hφcont : Continuous (fun q : (Fin d → ℝ) × ℝ => φ q.1 q.2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_snd))).mul
      (continuous_const.add (continuous_sqn.comp continuous_fst))
  have hφ1 : ∀ x, ∀ t ≤ T, 1 + sqn x ≤ φ x t := by
    intro x t htT
    have h1 : 1 ≤ Real.exp (lam * (T - t)) := by
      apply Real.one_le_exp
      have hl : 0 ≤ lam := by positivity
      exact mul_nonneg hl (by linarith)
    have := sqn_nonneg x
    nlinarith
  have hφpos : ∀ x, 0 < φ x t₁ := fun x => by positivity [sqn_nonneg x]
  set ε : ℝ := w x₀ t₁ / (2 * φ x₀ t₁) with hε
  have hεpos : 0 < ε := div_pos hpos (by linarith [hφpos x₀])
  set z : (Fin d → ℝ) → ℝ → ℝ := fun x t => w x t - ε * φ x t
  have hz₀ : z x₀ t₁ = w x₀ t₁ / 2 := by
    simp only [z, hε]
    field_simp [(hφpos x₀).ne']
    ring
  -- compact region where the maximum sits
  set K : Set (Fin d → ℝ) := {x | sqn x ≤ |M| / ε}
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : Fin d → ℝ) (Real.sqrt (|M| / ε))).of_isClosed_subset
      (isClosed_le continuous_sqn continuous_const) ?_
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt ((sq_le_sqn x i).trans hx)
  set S : Set ((Fin d → ℝ) × ℝ) := K ×ˢ Icc t₁ T
  have hSc : IsCompact S := hKc.prod isCompact_Icc
  have hSsub : S ⊆ univ ×ˢ Icc 0 T := fun q hq => ⟨mem_univ _, ⟨ht₁.1.le.trans hq.2.1, hq.2.2⟩⟩
  have hzc : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => z q.1 q.2) S :=
    (hcont.mono hSsub).sub (continuous_const.mul hφcont).continuousOn
  have hx₀K : x₀ ∈ K := by
    show sqn x₀ ≤ |M| / ε
    rw [le_div_iff₀ hεpos]
    have h1 := hφ1 x₀ t₁ ht₁.2.le
    have h2 := hM x₀ t₁ ⟨ht₁.1.le, ht₁.2.le⟩
    have h3 : 0 < z x₀ t₁ := by rw [hz₀]; linarith
    have h4 : ε * (1 + sqn x₀) ≤ ε * φ x₀ t₁ := mul_le_mul_of_nonneg_left h1 hεpos.le
    simp only [z] at h3
    nlinarith [le_abs_self M]
  obtain ⟨⟨xs, ts⟩, hsS, hsmax⟩ :=
    hSc.exists_isMaxOn ⟨(x₀, t₁), hx₀K, ⟨le_rfl, ht₁.2.le⟩⟩ hzc
  have hzs : z x₀ t₁ ≤ z xs ts :=
    hsmax (show ((x₀, t₁) : (Fin d → ℝ) × ℝ) ∈ S from ⟨hx₀K, ⟨le_rfl, ht₁.2.le⟩⟩)
  have hzspos : 0 < z xs ts := by rw [hz₀] at hzs; linarith
  -- the maximum over all of `ℝᵈ × [t₁, T]`
  have hglob : ∀ x, ∀ t ∈ Icc t₁ T, z x t ≤ z xs ts := by
    intro x t htI
    by_cases hxK : x ∈ K
    · exact hsmax (show ((x, t) : (Fin d → ℝ) × ℝ) ∈ S from ⟨hxK, htI⟩)
    · have hxK' : |M| / ε < sqn x := lt_of_not_ge hxK
      have h1 := hφ1 x t htI.2
      have h2 := hM x t ⟨ht₁.1.le.trans htI.1, htI.2⟩
      have h3 : |M| < ε * sqn x := by rwa [div_lt_iff₀' hεpos] at hxK'
      have h4 : ε * (1 + sqn x) ≤ ε * φ x t := mul_le_mul_of_nonneg_left h1 hεpos.le
      have : z x t < 0 := by
        simp only [z]
        nlinarith [le_abs_self M]
      linarith
  -- the maximum is not at the terminal time
  have htsT : ts < T := by
    rcases eq_or_lt_of_le hsS.2.2 with h | h
    · exfalso
      have h : ts = T := h
      rw [h] at hzspos
      simp only [z] at hzspos
      have := hT xs
      have : 0 < ε * φ xs T := mul_pos hεpos (by positivity [sqn_nonneg xs])
      linarith
    · exact h
  have hts : ts ∈ Ioo 0 T := ⟨ht₁.1.trans_le hsS.2.1, htsT⟩
  -- spatial derivatives at the maximum
  set c : ℝ := ε * Real.exp (lam * (T - ts))
  have hcpos : 0 < c := mul_pos hεpos (Real.exp_pos _)
  set W : (Fin d → ℝ) → ℝ := fun y => w y ts
  set fz : (Fin d → ℝ) → ℝ := fun y => W y - c * (1 + sqn y)
  have hfz_eq : ∀ y, fz y = z y ts := by
    intro y; simp only [fz, z, φ, W, c]; ring
  have hW2 : ContDiff ℝ 2 W := hx ts hts
  have hW1 : Differentiable ℝ W := hW2.differentiable (by norm_num)
  have hP1 : Differentiable ℝ (fun y : Fin d → ℝ => 1 + sqn y) :=
    (contDiff_const.add (contDiff_sqn (n := 1))).differentiable (by norm_num)
  have hfz2 : ContDiff ℝ 2 fz := hW2.sub (contDiff_const.mul (contDiff_const.add contDiff_sqn))
  have hfzmax : ∀ y, fz y ≤ fz xs := by
    intro y; rw [hfz_eq, hfz_eq]; exact hglob y ts hsS.2
  have hpfz : ∀ i y, pderiv i fz y = pderiv i W y - c * (2 * y i) := by
    intro i y
    simp only [fz]
    rw [pderiv_sub' i (hW1 y) ((hP1 y).const_mul c), pderiv_const_mul' i c (hP1 y),
      pderiv_one_add_sqn]
  have hgradW : ∀ i, grad W xs i = c * (2 * xs i) := by
    intro i
    have h0 : fderiv ℝ fz xs = 0 :=
      IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hfzmax)
    have : pderiv i fz xs = 0 := by simp [pderiv, h0]
    rw [hpfz] at this
    show pderiv i W xs = _
    linarith
  have hpW1 : ∀ i, Differentiable ℝ (pderiv i W) := by
    intro i
    have : ContDiff ℝ 1 (fun y => fderiv ℝ W y) := hW2.fderiv_right (by norm_num)
    exact (this.clm_apply contDiff_const).differentiable (by norm_num)
  have hDD : ∀ i, pderiv i (pderiv i W) xs ≤ 2 * c := by
    intro i
    have h := pderiv_pderiv_nonpos_of_isMaxOn i hfz2 hfzmax
    have hfun : pderiv i fz = fun y => pderiv i W y - c * (2 * y i) := funext (hpfz i)
    rw [hfun, pderiv_sub' i (hpW1 i xs)
      (((differentiableAt_apply i xs).const_mul 2).const_mul c),
      pderiv_const_mul' i c ((differentiableAt_apply i xs).const_mul 2),
      pderiv_const_mul' i 2 (differentiableAt_apply i xs), pderiv_coord] at h
    linarith
  -- time derivative at the maximum
  set A : ℝ := deriv (w xs) ts
  have hexp : HasDerivAt (fun s => Real.exp (lam * (T - s)))
      (Real.exp (lam * (T - ts)) * (lam * -1)) ts :=
    (((hasDerivAt_id ts).const_sub T).const_mul lam).exp
  have hhd : HasDerivAt (fun s => z xs s) (A + lam * c * (1 + sqn xs)) ts := by
    have := (ht xs ts hts).hasDerivAt.sub ((hexp.mul_const (1 + sqn xs)).const_mul ε)
    convert this using 1
    simp only [c, A]; ring
  have hA : A + lam * c * (1 + sqn xs) ≤ 0 := by
    refine deriv_nonpos_of_right_max hhd (sub_pos.mpr htsT) ?_
    intro s hs
    exact hglob xs (ts + s) ⟨by linarith [hsS.2.1, hs.1], by linarith [hs.2]⟩
  -- the equation at the maximum
  have hE := heq ts hts xs
  have hdiv : divergence (grad fun y => w y ts) xs = ∑ i, pderiv i (pderiv i W) xs := rfl
  rw [hdiv] at hE
  have hsumDD : ∑ i, pderiv i (pderiv i W) xs ≤ D * (2 * c) := by
    calc ∑ i, pderiv i (pderiv i W) xs ≤ ∑ _i : Fin d, 2 * c := Finset.sum_le_sum fun i _ => hDD i
      _ = D * (2 * c) := by simp [D]
  have hsumb : -(c * B) * (D + sqn xs) ≤ ∑ i, b xs ts i * grad (fun y => w y ts) xs i := by
    have hterm : ∀ i, -(c * B) * (1 + xs i ^ 2) ≤ b xs ts i * grad (fun y => w y ts) xs i := by
      intro i
      have hg : grad (fun y => w y ts) xs i = c * (2 * xs i) := hgradW i
      rw [hg]
      have hbi := hb xs ts hts i
      have h2 : 2 * |xs i| ≤ 1 + xs i ^ 2 := by
        nlinarith [sq_abs (xs i), sq_nonneg (|xs i| - 1)]
      have h3 : -(B * (2 * |xs i|)) ≤ b xs ts i * (2 * xs i) := by
        have := abs_mul (b xs ts i) (2 * xs i)
        have h4 : |b xs ts i * (2 * xs i)| ≤ B * (2 * |xs i|) := by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_right hbi (by positivity)
        linarith [neg_abs_le (b xs ts i * (2 * xs i))]
      have h5 : -(c * B) * (1 + xs i ^ 2) ≤ -(c * (B * (2 * |xs i|))) := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hcpos.le hB)
        nlinarith
      have h6 : -(c * (B * (2 * |xs i|))) ≤ b xs ts i * (c * (2 * xs i)) := by
        have := mul_le_mul_of_nonneg_left h3 hcpos.le
        nlinarith
      linarith
    calc -(c * B) * (D + sqn xs) = ∑ i, -(c * B) * (1 + xs i ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp [D, sqn]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hkey : lam * c * (1 + sqn xs) - D * (2 * c) - c * B * (D + sqn xs) =
      c * ((B + 1) + (2 * D + B * D + 1) * sqn xs) := by simp only [lam]; ring
  have hpos' : 0 < c * ((B + 1) + (2 * D + B * D + 1) * sqn xs) := by
    apply mul_pos hcpos
    have hD : 0 ≤ D := Nat.cast_nonneg d
    have := sqn_nonneg xs
    have : 0 ≤ (2 * D + B * D + 1) * sqn xs := by positivity
    linarith
  nlinarith


theorem pderiv_neg' (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (fun y => -f y) x = -pderiv i f x := by
  simp [pderiv, fderiv_fun_neg]

theorem divergence_grad_neg (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    divergence (grad fun y => -f y) x = -divergence (grad f) x := by
  simp only [divergence, grad]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => pderiv i (fun z => -f z) y) = fun y => -pderiv i f y :=
    funext fun y => pderiv_neg' f i y
  rw [this, pderiv_neg']

/-- **Uniqueness for the backward linear equation.** A bounded `w`, continuous on `ℝᵈ × [0, T]`,
`C²` in space and differentiable in time on `ℝᵈ × (0, T)`, solving `-∂ₜw - Δw + b · ∇w = 0` with a
bounded drift and `w(·, T) = 0`, vanishes on `ℝᵈ × [0, T]`. -/
theorem eq_zero_of_backward_eq {w : (Fin d → ℝ) → ℝ → ℝ} {b : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {T B M : ℝ} (hB : 0 ≤ B)
    (hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ Icc 0 T))
    (hM : ∀ x, ∀ t ∈ Icc 0 T, |w x t| ≤ M)
    (hx : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => w x t))
    (ht : ∀ x, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (w x) t)
    (hb : ∀ x, ∀ t ∈ Ioo 0 T, ∀ i, |b x t i| ≤ B)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, -deriv (w x) t - divergence (grad fun y => w y t) x +
      ∑ i, b x t i * grad (fun y => w y t) x i = 0)
    (hT : ∀ x, w x T = 0) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t = 0 := by
  have h1 := le_zero_of_backward_le hB hcont (fun x t ht => (le_abs_self _).trans (hM x t ht)) hx
    ht hb (fun t ht x => (heq t ht x).le) (fun x => (hT x).le)
  have h2 := le_zero_of_backward_le (w := fun x t => -w x t) (b := b) (M := M) hB
    (by simpa using hcont.neg)
    (fun x t ht => (neg_le_abs _).trans (hM x t ht)) (fun t ht => (hx t ht).neg)
    (fun x t ht' => (ht x t ht').neg) hb
    (by
      intro t ht' x
      have hd : deriv (fun s => -w x s) t = -deriv (w x) t := deriv.fun_neg
      have hg : ∀ i, grad (fun y => -w y t) x i = -grad (fun y => w y t) x i :=
        fun i => pderiv_neg' _ i x
      rw [hd, divergence_grad_neg, Finset.sum_congr rfl fun i _ => by rw [hg i]]
      have := heq t ht' x
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith)
    (fun x => by simp [hT x])
  intro x t ht'
  have := h2 x t ht'
  linarith [h1 x t ht']

end MathlibExt.GameTheory.MFGUniqueness
