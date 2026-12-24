/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensity
public import Mathlib

/-!
# From line configurations to all separated configurations (Qiu, `angle.tex`, l.200)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section "Eliminating the angular modes", second paragraph: "... Each coefficient is real analytic
on `𝒞_k` by the uniform derivative estimates of Section `sec:regularity` on compact rotation
orbits. Connectedness extends the vanishing coefficients to all separated configurations."

This file proves the parts of that paragraph that do not depend on the concrete line
configurations:

* `isPreconnected_sepSet`: for `2 ≤ d`, the pairwise distinct configurations
  `𝒞_k = sepSet d k ⊆ (ℝ^d)^k` are (pre)connected (complement of finitely many subspaces of
  codimension `d ≥ 2`; route: two segments through a point outside finitely many proper
  subspaces, which have Haar measure zero).
* `diagCLM`, `mapsTo_sepSet_diag`: a linear map of `ℝ^d` acting on every slot; injective maps
  preserve `𝒞_k`.
* `eqOn_sepSet_of_analytic`: **analytic propagation**. If `S` is real analytic on `𝒞_k` and a
  finite linear combination `Σ c_j S (L_j x)` (each `L_j` mapping `𝒞_k` to itself) vanishes on a
  nonempty open `U ⊆ 𝒞_k`, it vanishes on `𝒞_k`.
* `rotInv_of_analytic`, `bandShift_of_analytic`: the two instances used by Qiu, odd order
  (`S (R x) = S x`) and even order (the shift identity below).
* `band_of_shift`: **the band criterion without Fourier coefficients of `S`**. A continuous
  `2π`-periodic `g : ℝ → ℂ` with
  `g(θ+3a) − (1+2cos 4a) g(θ+2a) + (1+2cos 4a) g(θ+a) − g θ = 0` for all `θ, a` is
  `c₀ + c₄ e^{4iθ} + c₋₄ e^{−4iθ}`. (The polynomial is `(T−1)(T−e^{4ia})(T−e^{−4ia})` in the
  shift `T`; with `a = 1` and `π` irrational it kills every other frequency.) This replaces Qiu's
  analyticity of the Fourier coefficients by finitely many compositions of `S` with rotations,
  so no parametric-integral analyticity is needed.

Real analyticity of the separated density is NOT proved here; it enters as the hypothesis
`AnalyticOnNhd ℝ S (sepSet d k)`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepExtension

open Set Filter Topology MeasureTheory Complex
open scoped Real
open StatMech.Ising.Scaling.SepDensity

variable {d k : ℕ}

/-! ## Connectedness of `𝒞_k` -/

/-- The difference of two slots, `x ↦ x i - x j`. -/
noncomputable def slotDiff (i j : Fin k) : (Fin k → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) j

@[simp] theorem slotDiff_apply (i j : Fin k) (x : Fin k → Fin d → ℝ) :
    slotDiff i j x = x i - x j := by
  simp [slotDiff]

theorem slotDiff_surjective {i j : Fin k} (hij : i ≠ j) :
    Function.Surjective (slotDiff (d := d) i j) := by
  intro v
  refine ⟨Pi.single i v, ?_⟩
  simp [slotDiff_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]

/-- The points `z` such that the segment from `x` to `z` can meet `{x i = x j}`. -/
noncomputable def badSub (i j : Fin k) (x : Fin k → Fin d → ℝ) :
    Submodule ℝ (Fin k → Fin d → ℝ) :=
  (Submodule.span ℝ {slotDiff i j x}).comap (slotDiff i j)

theorem badSub_ne_top (hd : 2 ≤ d) {i j : Fin k} (hij : i ≠ j) (x : Fin k → Fin d → ℝ) :
    badSub i j x ≠ ⊤ := by
  intro htop
  have hspan : Submodule.span ℝ {slotDiff i j x} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨z, rfl⟩ := slotDiff_surjective hij v
    have : z ∈ badSub i j x := htop ▸ Submodule.mem_top
    exact this
  have h1 : Module.finrank ℝ (Submodule.span ℝ {slotDiff i j x}) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({slotDiff i j x} : Set (Fin d → ℝ))
    simpa using this
  rw [hspan, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- A segment from `x ∈ 𝒞_k` to a point outside every `badSub i j x` stays in `𝒞_k`. -/
theorem segment_subset_sepSet {x z : Fin k → Fin d → ℝ} (hx : x ∈ sepSet d k)
    (hz : ∀ i j, i ≠ j → z ∉ badSub i j x) : segment ℝ x z ⊆ sepSet d k := by
  intro p hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  intro i j hij heq
  apply hz i j hij
  have hl : slotDiff i j (AffineMap.lineMap x z t) = 0 := by
    simp [slotDiff_apply, heq]
  have hlin : slotDiff i j (AffineMap.lineMap x z t) =
      slotDiff i j x + t • (slotDiff i j z - slotDiff i j x) := by
    simp only [AffineMap.lineMap_apply_module, map_add, map_smul]
    module
  have hx' : slotDiff i j x ≠ 0 := by
    rw [slotDiff_apply, ne_eq, sub_eq_zero]; exact hx hij
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [hlin, zero_smul, add_zero] at hl; exact hx' hl
  show slotDiff i j z ∈ Submodule.span ℝ {slotDiff i j x}
  rw [Submodule.mem_span_singleton]
  refine ⟨1 - t⁻¹, ?_⟩
  rw [hl] at hlin
  have : t • slotDiff i j z = (t - 1) • slotDiff i j x := by
    have := hlin.symm
    rw [smul_sub] at this
    rw [sub_smul, one_smul]
    linear_combination (norm := module) this
  have := congrArg (fun v => t⁻¹ • v) this
  simp only [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
  rw [this]
  congr 1
  field_simp

/-- Finitely many proper subspaces do not cover `(ℝ^d)^k`. -/
theorem exists_not_mem_badSub (hd : 2 ≤ d) (x y : Fin k → Fin d → ℝ) :
    ∃ z, ∀ i j, i ≠ j → z ∉ badSub i j x ∧ z ∉ badSub i j y := by
  by_contra hcon
  push Not at hcon
  have hcover : (univ : Set (Fin k → Fin d → ℝ)) ⊆
      ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j),
        ((badSub i j x : Set (Fin k → Fin d → ℝ)) ∪ badSub i j y) := by
    intro z _
    obtain ⟨i, j, hij, h⟩ := hcon z
    simp only [mem_iUnion, mem_union, SetLike.mem_coe]
    by_cases hx : z ∈ badSub i j x
    · exact ⟨i, j, hij, Or.inl hx⟩
    · exact ⟨i, j, hij, Or.inr (h hx)⟩
  have h0 : volume (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j),
      ((badSub i j x : Set (Fin k → Fin d → ℝ)) ∪ badSub i j y)) = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
    exact measure_union_null (Measure.addHaar_submodule _ _ (badSub_ne_top hd hij x))
      (Measure.addHaar_submodule _ _ (badSub_ne_top hd hij y))
  have hu := measure_mono_null hcover h0
  have hd0 : (0 : ℕ) < d := by omega
  have : volume (univ : Set (Fin k → Fin d → ℝ)) ≠ 0 :=
    (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  exact this hu

/-- **`𝒞_k` is preconnected** for `2 ≤ d`. -/
theorem isPreconnected_sepSet (hd : 2 ≤ d) : IsPreconnected (sepSet d k) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨z, hz⟩ := exists_not_mem_badSub hd x y
  have h1 := segment_subset_sepSet hx fun i j hij => (hz i j hij).1
  have h2 := segment_subset_sepSet hy fun i j hij => (hz i j hij).2
  refine ⟨segment ℝ x z ∪ segment ℝ y z, union_subset h1 h2, Or.inl (left_mem_segment _ _ _),
    Or.inr (left_mem_segment _ _ _), ?_⟩
  exact (convex_segment x z).isPreconnected.union z (right_mem_segment _ _ _)
    (right_mem_segment _ _ _) (convex_segment y z).isPreconnected

/-! ## Slotwise linear maps -/

/-- A linear map of `ℝ^d` applied to every slot. -/
noncomputable def diagCLM (O : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    (Fin k → Fin d → ℝ) →L[ℝ] (Fin k → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => O.comp (ContinuousLinearMap.proj i)

@[simp] theorem diagCLM_apply (O : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (x : Fin k → Fin d → ℝ)
    (i : Fin k) : diagCLM O x i = O (x i) := rfl

/-- Injective slotwise maps preserve `𝒞_k`. -/
theorem mapsTo_sepSet_diag {O : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hO : Function.Injective O) :
    MapsTo (diagCLM (k := k) O) (sepSet d k) (sepSet d k) := by
  intro x hx i j hij h
  exact hx hij (hO (by simpa using h))

/-! ## Analytic propagation -/

/-- **Analytic propagation on `𝒞_k`** (Qiu: "Connectedness extends the vanishing coefficients to
all separated configurations"). -/
theorem eqOn_sepSet_of_analytic (hd : 2 ≤ d) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : AnalyticOnNhd ℝ S (sepSet d k)) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (L : ι → (Fin k → Fin d → ℝ) →L[ℝ] (Fin k → Fin d → ℝ))
    (hL : ∀ j ∈ s, MapsTo (L j) (sepSet d k) (sepSet d k)) {U : Set (Fin k → Fin d → ℝ)}
    (hU : IsOpen U) (hU0 : U.Nonempty) (hUs : U ⊆ sepSet d k)
    (h0 : ∀ x ∈ U, ∑ j ∈ s, c j * S (L j x) = 0) :
    ∀ x ∈ sepSet d k, ∑ j ∈ s, c j * S (L j x) = 0 := by
  have hG : AnalyticOnNhd ℝ (fun x => ∑ j ∈ s, c j * S (L j x)) (sepSet d k) := by
    intro x hx
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    exact analyticAt_const.mul ((hS _ (hL j hj hx)).comp ((L j).analyticAt _))
  obtain ⟨x₀, hx₀⟩ := hU0
  have hev : (fun x => ∑ j ∈ s, c j * S (L j x)) =ᶠ[𝓝 x₀] 0 :=
    Filter.mem_of_superset (hU.mem_nhds hx₀) fun x hx => h0 x hx
  intro x hx
  exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_sepSet hd)
    (hUs hx₀) hev hx

/-- **Odd orders**: invariance of an analytic `S` under one injective slotwise map, on a
nonempty open subset of `𝒞_k`, holds on all of `𝒞_k`. -/
theorem rotInv_of_analytic (hd : 2 ≤ d) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : AnalyticOnNhd ℝ S (sepSet d k)) {O : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hO : Function.Injective O) {U : Set (Fin k → Fin d → ℝ)} (hU : IsOpen U)
    (hU0 : U.Nonempty) (hUs : U ⊆ sepSet d k) (h0 : ∀ x ∈ U, S (diagCLM O x) = S x) :
    ∀ x ∈ sepSet d k, S (diagCLM O x) = S x := by
  have := eqOn_sepSet_of_analytic hd hS (Finset.univ : Finset (Fin 2)) ![1, -1]
    ![diagCLM O, ContinuousLinearMap.id ℝ _]
    (fun j _ => by
      fin_cases j
      · exact mapsTo_sepSet_diag hO
      · exact mapsTo_id _)
    hU hU0 hUs (fun x hx => by simp [Fin.sum_univ_two, h0 x hx])
  intro x hx
  have h := this x hx
  simp [Fin.sum_univ_two] at h
  linarith

/-- The shift coefficient `1 + 2 cos 4a`. -/
noncomputable def shiftCoeff (a : ℝ) : ℝ := 1 + 2 * Real.cos (4 * a)

/-- **Even orders**: the band shift identity for a one-parameter family `R` of injective slotwise
maps, at the four angles `θ, θ+a, θ+2a, θ+3a`, propagates from `U` to `𝒞_k`. -/
theorem bandShift_of_analytic (hd : 2 ≤ d) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : AnalyticOnNhd ℝ S (sepSet d k)) (R : ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hR : ∀ θ, Function.Injective (R θ)) (θ a : ℝ) {U : Set (Fin k → Fin d → ℝ)}
    (hU : IsOpen U) (hU0 : U.Nonempty) (hUs : U ⊆ sepSet d k)
    (h0 : ∀ x ∈ U, S (diagCLM (R (θ + 3 * a)) x) - shiftCoeff a * S (diagCLM (R (θ + 2 * a)) x)
      + shiftCoeff a * S (diagCLM (R (θ + a)) x) - S (diagCLM (R θ) x) = 0) :
    ∀ x ∈ sepSet d k, S (diagCLM (R (θ + 3 * a)) x) - shiftCoeff a * S (diagCLM (R (θ + 2 * a)) x)
      + shiftCoeff a * S (diagCLM (R (θ + a)) x) - S (diagCLM (R θ) x) = 0 := by
  have key := eqOn_sepSet_of_analytic hd hS (Finset.univ : Finset (Fin 4))
    ![1, -shiftCoeff a, shiftCoeff a, -1]
    ![diagCLM (R (θ + 3 * a)), diagCLM (R (θ + 2 * a)), diagCLM (R (θ + a)), diagCLM (R θ)]
    (fun j _ => by fin_cases j <;> exact mapsTo_sepSet_diag (hR _))
    hU hU0 hUs (fun x hx => by
      have := h0 x hx
      simp only [Fin.sum_univ_four]
      simp
      linarith)
  intro x hx
  have h := key x hx
  simp only [Fin.sum_univ_four] at h
  simp at h
  linarith

/-! ## The band criterion -/

/-- The shift polynomial at frequency `n`: `e^{3ina} − c e^{2ina} + c e^{ina} − 1`. -/
theorem shift_factor (n : ℤ) (a : ℝ) :
    exp (3 * (n * a * I)) - (shiftCoeff a : ℂ) * exp (2 * (n * a * I)) +
        (shiftCoeff a : ℂ) * exp (n * a * I) - 1 =
      (exp (n * a * I) - 1) * (exp (n * a * I) - exp (4 * a * I)) *
        (exp (n * a * I) - exp (-(4 * a * I))) := by
  have hc : (shiftCoeff a : ℂ) = 1 + exp (4 * a * I) + exp (-(4 * a * I)) := by
    rw [shiftCoeff]
    push_cast
    rw [Complex.cos]
    have : (4 * (a : ℂ)) * I = 4 * a * I := by ring
    have h2 : -(4 * (a : ℂ)) * I = -(4 * a * I) := by ring
    rw [this, h2]
    ring
  have e3 : exp (3 * (n * a * I)) = exp (n * a * I) ^ 3 := by
    rw [← Complex.exp_nat_mul]; norm_num
  have e2 : exp (2 * (n * a * I)) = exp (n * a * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; norm_num
  have hm : exp (4 * a * I) * exp (-(4 * a * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [e3, e2, hc]
  linear_combination (1 - exp (n * a * I)) * hm

theorem exp_int_mul_I_ne_one {m : ℤ} (hm : m ≠ 0) : exp ((m : ℂ) * I) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hn' : (m : ℂ) = n * (2 * π) := by
    have := congrArg (fun z => z / I) hn
    simp only [mul_div_assoc, div_self I_ne_zero, mul_one] at this
    rw [this]
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hn'; exact hm hn'
  have : (m : ℝ) = n * (2 * π) := by exact_mod_cast hn'
  have hpi : π = (m : ℝ) / (2 * n) := by
    field_simp; linarith
  exact irrational_pi ⟨(m : ℚ) / (2 * n), by rw [hpi]; push_cast; ring⟩

/-- At `a = 1` the shift polynomial vanishes only at the frequencies `0, ±4`. -/
theorem shift_factor_ne_zero {n : ℤ} (h0 : n ≠ 0) (h4 : n ≠ 4) (hm4 : n ≠ -4) :
    (exp (n * (1 : ℝ) * I) - 1) * (exp (n * (1 : ℝ) * I) - exp (4 * (1 : ℝ) * I)) *
        (exp (n * (1 : ℝ) * I) - exp (-(4 * (1 : ℝ) * I))) ≠ 0 := by
  push_cast
  simp only [mul_one]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact sub_ne_zero.mpr (exp_int_mul_I_ne_one h0)
  · intro h
    have h' : exp (((n - 4 : ℤ) : ℂ) * I) = 1 := by
      rw [sub_eq_zero] at h
      push_cast
      rw [sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    exact exp_int_mul_I_ne_one (sub_ne_zero.mpr h4) h'
  · intro h
    have h' : exp (((n + 4 : ℤ) : ℂ) * I) = 1 := by
      rw [sub_eq_zero] at h
      push_cast
      rw [add_mul, Complex.exp_add, h, ← Complex.exp_add]
      simp
    exact exp_int_mul_I_ne_one (by omega) h'

/-- Translation multiplies a Fourier integral by a phase (period `2π`). -/
theorem integral_shift {g : ℝ → ℂ} (hper : ∀ x, g (x + 2 * π) = g x) (n : ℤ) (a : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, g (x + a) * exp (-(n * x * I)) =
      exp (n * a * I) * ∫ x in (0 : ℝ)..2 * π, g x * exp (-(n * x * I)) := by
  set G : ℝ → ℂ := fun y => g y * exp (-(n * y * I)) with hG
  have h1 : (fun x : ℝ => g (x + a) * exp (-(n * x * I))) =
      fun x => exp (n * a * I) * G (x + a) := by
    funext x
    simp only [hG]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  congr 1
  have hGp : Function.Periodic G (2 * π) := fun y => by
    simp only [hG]
    rw [hper]
    congr 1
    have : -((n : ℂ) * ((y + 2 * π : ℝ) : ℂ) * I) = -(n * y * I) + (-n : ℤ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have := hGp.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [zero_add, add_comm (2 * π) a, this]

/-- **Finite Fourier series** for a continuous periodic function on `ℝ`: if its coefficients
vanish off a finite set `s`, it is the trigonometric polynomial with those frequencies. -/
theorem eq_trigPoly_of_coeff {g : ℝ → ℂ} (hg : Continuous g) {T : ℝ} (hT : 0 < T)
    (hper : ∀ x, g (x + T) = g x) (s : Finset ℤ)
    (hz : ∀ n ∉ s, ∫ x in (0 : ℝ)..T, g x * exp (-(2 * π * I * n * x) / T) = 0) :
    ∃ c : ℤ → ℂ, ∀ x : ℝ, g x = ∑ n ∈ s, c n * exp (2 * π * I * n * x / T) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hq0 : g 0 = g (0 + T) := by rw [hper]
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 g, AddCircle.liftIco_continuous hq0
    hg.continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff F n =
      (1 / T : ℂ) * ∫ x in (0 : ℝ)..T, g x * exp (-(2 * π * I * n * x) / T) := by
    intro n
    change fourierCoeff (AddCircle.liftIco T 0 g) n = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, smul_eq_mul]
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [fourier_coe_apply]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hvan : ∀ n ∉ s, fourierCoeff F n = 0 := fun n hn => by rw [hcoef, hz n hn, mul_zero]
  have hzero : ∀ n ∉ s, fourierCoeff F n • (fourier n : C(AddCircle T, ℂ)) = 0 := by
    intro n hn
    rw [hvan n hn, zero_smul]
  have hsum : Summable (fourierCoeff F) := summable_of_ne_finset_zero (s := s) hvan
  refine ⟨fourierCoeff F, ?_⟩
  set P : ℝ → ℂ := fun x => ∑ n ∈ s, fourierCoeff F n * exp (2 * π * I * n * x / T)
  have hreal : ∀ x ∈ Ico (0 : ℝ) T, g x = P x := by
    intro x hx
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle T)
    have h2 : HasSum (fun i => fourierCoeff F i • fourier i (x : AddCircle T))
        (∑ i ∈ s, fourierCoeff F i • fourier i (x : AddCircle T)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        have := congrArg (fun g : C(AddCircle T, ℂ) => g (x : AddCircle T)) (hzero i hi)
        simpa using this
    have hFx : F (x : AddCircle T) = g x := by
      change AddCircle.liftIco T 0 g x = _
      rw [AddCircle.liftIco_coe_apply (by simpa using hx)]
    rw [← hFx, h1.unique h2]
    simp only [P, smul_eq_mul, fourier_coe_apply]
  have hgp : Function.Periodic g T := hper
  have hPp : Function.Periodic P T := fun x => by
    simp only [P]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have : 2 * π * I * n * ((x + T : ℝ) : ℂ) / T = 2 * π * I * n * x / T + n * (2 * π * I) := by
      push_cast; field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  intro x
  have hy := toIcoMod_mem_Ico hT 0 x
  rw [zero_add] at hy
  have hx : toIcoMod hT 0 x + toIcoDiv hT 0 x • T = x := toIcoMod_add_toIcoDiv_zsmul hT 0 x
  rw [← hx, (hgp.zsmul _) _, hreal _ hy]
  exact ((hPp.zsmul _) _).symm

/-- **The band criterion** (even orders). A continuous `2π`-periodic `g` satisfying the shift
identity for every `θ` (at the single step `a = 1`) has only the frequencies `0, ±4`. -/
theorem band_of_shift {g : ℝ → ℂ} (hg : Continuous g) (hper : ∀ x, g (x + 2 * π) = g x)
    (hshift : ∀ θ : ℝ, g (θ + 3 * 1) - (shiftCoeff 1 : ℂ) * g (θ + 2 * 1) +
      (shiftCoeff 1 : ℂ) * g (θ + 1) - g θ = 0) :
    ∃ c0 c4 cm4 : ℂ, ∀ θ : ℝ, g θ = c0 + c4 * exp (4 * I * θ) + cm4 * exp (-4 * I * θ) := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hexp : ∀ (n : ℤ) (x : ℝ), -(2 * π * I * n * x) / (2 * π : ℝ) = -(n * x * I) := by
    intro n x; push_cast; field_simp
  set s : Finset ℤ := {-4, 0, 4}
  obtain ⟨c, hc⟩ := eq_trigPoly_of_coeff hg hT hper s fun n hn => by
    simp only [hexp]
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨hm4, h0, h4⟩ := hn
    have hint : ∀ b : ℝ, IntervalIntegrable (fun x : ℝ => g (x + b) * exp (-(n * x * I)))
        volume 0 (2 * π) := fun b =>
      ((hg.comp (continuous_id.add continuous_const)).mul
        (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
    have hint0 : IntervalIntegrable (fun x : ℝ => g x * exp (-(n * x * I))) volume 0 (2 * π) := by
      simpa using hint 0
    have hsum : ∫ x in (0 : ℝ)..2 * π, (g (x + 3 * 1) - (shiftCoeff 1 : ℂ) * g (x + 2 * 1) +
        (shiftCoeff 1 : ℂ) * g (x + 1) - g x) * exp (-(n * x * I)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun x _ => by
        simp only; rw [hshift x, zero_mul]), intervalIntegral.integral_zero]
    have hexpand : ∫ x in (0 : ℝ)..2 * π, (g (x + 3 * 1) - (shiftCoeff 1 : ℂ) * g (x + 2 * 1) +
        (shiftCoeff 1 : ℂ) * g (x + 1) - g x) * exp (-(n * x * I)) =
        (exp (n * (3 * 1 : ℝ) * I) - (shiftCoeff 1 : ℂ) * exp (n * (2 * 1 : ℝ) * I) +
          (shiftCoeff 1 : ℂ) * exp (n * (1 : ℝ) * I) - 1) *
          ∫ x in (0 : ℝ)..2 * π, g x * exp (-(n * x * I)) := by
      have e : (fun x : ℝ => (g (x + 3 * 1) - (shiftCoeff 1 : ℂ) * g (x + 2 * 1) +
          (shiftCoeff 1 : ℂ) * g (x + 1) - g x) * exp (-(n * x * I))) =
          fun x => g (x + 3 * 1) * exp (-(n * x * I)) -
            (shiftCoeff 1 : ℂ) * (g (x + 2 * 1) * exp (-(n * x * I))) +
            (shiftCoeff 1 : ℂ) * (g (x + 1) * exp (-(n * x * I))) - g x * exp (-(n * x * I)) := by
        funext x; ring
      rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_add,
        intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_shift hper, integral_shift hper,
        integral_shift hper]
      · ring
      all_goals first
        | exact hint _
        | exact hint0
        | exact (hint _).const_mul _
        | exact (hint _).sub ((hint _).const_mul _)
        | exact ((hint _).sub ((hint _).const_mul _)).add ((hint _).const_mul _)
    rw [hexpand] at hsum
    have hf : (exp (n * (3 * 1 : ℝ) * I) - (shiftCoeff 1 : ℂ) * exp (n * (2 * 1 : ℝ) * I) +
        (shiftCoeff 1 : ℂ) * exp (n * (1 : ℝ) * I) - 1) ≠ 0 := by
      have e3 : exp (n * (3 * 1 : ℝ) * I) = exp (3 * (n * (1 : ℝ) * I)) := by
        congr 1; push_cast; ring
      have e2 : exp (n * (2 * 1 : ℝ) * I) = exp (2 * (n * (1 : ℝ) * I)) := by
        congr 1; push_cast; ring
      rw [e3, e2, shift_factor]
      exact shift_factor_ne_zero h0 h4 hm4
    exact (mul_eq_zero.mp hsum).resolve_left hf
  refine ⟨c 0, c 4, c (-4), fun θ => ?_⟩
  rw [hc θ]
  simp only [s]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : 2 * π * I * ((4 : ℤ) : ℂ) * θ / ((2 * π : ℝ) : ℂ) = 4 * I * θ := by
    push_cast; field_simp
  have e2 : 2 * π * I * ((-4 : ℤ) : ℂ) * θ / ((2 * π : ℝ) : ℂ) = -4 * I * θ := by
    push_cast; field_simp
  rw [e1, e2]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  ring

end StatMech.Ising.Scaling.SepExtension
