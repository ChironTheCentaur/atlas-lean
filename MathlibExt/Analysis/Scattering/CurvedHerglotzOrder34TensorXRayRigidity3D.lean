/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D

/-!
# Curved-Metric 3D Herglotz Order-`m`, Order-3 & Order-4 Radial-Gauge Tensor X-Ray Injectivity

Proves **arbitrary-amplitude (non-near-flat) 3D curved-metric radial-gauge higher-order symmetric
tensor X-ray injectivity**—uniformly for **all orders `m ≥ 1`**, with specialized **order-3 &
order-4 (linearized curved-metric Hooke–`qP`) mixed-parity** and **first-variation (linearised)
quartic-Finsler** theorems—on any `C²` simple Herglotz radial ball `(B_R, g₀ = n(‖x‖)² |dx|²)
⊂ ℝ³`, both globally on `Metric.closedBall 0 R \ {0}` and locally on any outer shell
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (`0 < r₀ < R`).

Scope: every tensor theorem here assumes the unknown is already in radial gauge
(`IsRadialGaugeMultilinear`: `T(x)` kills any tuple containing `x`). Nothing here shows that a
general symmetric tensor can be moved into that gauge, so these are injectivity results on the
radial-gauge slice, not s-injectivity. The quartic-Finsler theorems use stationarity at `ε = 0`,
i.e. the linear transform `I₄ C + I₃ T`.

1. **Arbitrary-order `m` symmetric tensor X-ray transform, `(-1)^m` parity & polarization
   (`symTensorXRayIntegral`, `symTensorXRayIntegral_reverse`,
   `symMultilinear_eq_zero_of_diag_zero`, `symMTensor_eq_zero_of_radial_gauge_and_tan_diag`):**
   Defines the parametrization-invariant order-`m` geodesic X-ray integral
   `I_m T(γ) = ∫₀¹ T(γ t)(γ' t, …, γ' t) / (n(‖γ t‖) ‖γ' t‖)^{m - 1} dt`, proves exact
   orientation-reversal parity `I_m T(c_rev) = (-1)^m I_m T(c)`, and proves the arbitrary-order
   `m`-linear polarization theorem over `ℝ` via `Finset.powerset` inclusion–exclusion.
2. **Canonical minimizing Clairaut geodesic with arbitrary-order polar reduction & conformal
   symmetric covariant derivative gauge kernel (`conformalChristoffel`, `conformalSymCovDerivDiag`,
   `exists_minimizing_clairaut_symMTensor`):** Reusing `fermat_clairaut_branch_deriv` from
   `CurvedHerglotzSymmetric2TensorXRayRigidity3D`, establishes BOTH:
   - exact radial-gauge polar reduction `I_m T(c) = p^m ∫ r^{m-1} (T⁺ + T⁻) / (ρ^{2(m-1)} √(ρ²-p²))`
     for every `m ≥ 1`, AND
   - exact forward gauge kernel `∫₀¹ d^s_{g₀} v (γ)(γ', …, γ') / (n ‖γ'‖)^{k+1} dt = 0` for every
     `C¹` symmetric `(k+1)`-tensor potential `v` vanishing on `S²_R` (`k : ℕ`, covering orders
     `m = k + 2 = 2, 3, 4, …`).
3. **Arbitrary-order `m ≥ 1` curved-metric 3D radial-gauge X-ray injectivity (outer-shell &
   global):** `curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D` and
   `curved_herglotz_symMTensor_radial_gauge_xray_injectivity_3D` recover `T ≡ 0` via the unified
   Volterra scaling `mode(r) / (r^m n(r)^{2m})` feeding directly into `plane_mode_volterra_eq_zero`.
4. **Nonlinear curved-metric quartic-Finsler (`qP`-Hooke order-4 + cubic order-3) length &
   unconditional first variation (`quarticFinslerLen`, `hasDerivAt_quarticFinslerLen_zero`):**
   Proves `HasDerivAt (quarticFinslerLen n C T · c) (I₄ C(c) + I₃ T(c)) 0` with NO non-vanishing
   speed (`γ' t ≠ 0`) or origin-avoidance hypothesis, working simultaneously for global and
   outer-shell fields.
5. **Mixed-parity order-3/4 & first-variation (linearised) quartic-Finsler rigidity +
   interior-cloaking converse +
   `quadIndex 1 10` witness (`curved_herglotz_outerShell_order34_xray_rigidity_3D`,
   `curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D`,
   `curved_herglotz_nonlinear_quarticFinsler_rigidity_3D`,
   `outerShell_quarticFinsler_cloaking_converse`,
   `quadIndex_outerShell_nonlinear_quarticFinsler_rigidity_3D_example`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Arbitrary-Order `m` Tensor X-Ray Transform, Parity & Polarization -/

/-- Symmetry of an `m`-multilinear form under all permutations of `Fin m`. -/
def IsSymMultilinear (m : ℕ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (u : Fin m → V), B (u ∘ σ) = B u

/-- Radial gauge condition at `x`: `B` annihilates any `m`-tuple containing `x`. -/
def IsRadialGaugeMultilinear (m : ℕ) (x : V)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ) : Prop :=
  ∀ (u : Fin m → V), (∃ i : Fin m, u i = x) → B u = 0

omit [CompleteSpace V] in
private lemma continuous_cmm_uncurry (m : ℕ) :
    Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ × (Fin m → V) =>
      q.1 q.2) :=
  continuous_iff_continuousAt.2 fun q =>
    (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry q).continuousAt

omit [CompleteSpace V] in
private lemma orthonormal_rot_frame {v₁ v₂ : V} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hv₁₂ : inner ℝ v₁ v₂ = 0) (φ : ℝ) :
    ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ = 1 ∧
      ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ = 1 ∧
      inner ℝ (Real.cos φ • v₁ + Real.sin φ • v₂) ((-Real.sin φ) • v₁ + Real.cos φ • v₂) = 0 := by
  have hv₂₁ : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, hv₁₂]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖Real.cos φ • v₁ + Real.sin φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · have hsq : ‖(-Real.sin φ) • v₁ + Real.cos φ • v₂‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hv₁, hv₂, hv₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq φ]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  · rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, hv₂, hv₁₂, hv₂₁]
    simp only [conj_trivial]; ring

private lemma herglotz_index_lower_bound {n : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ r ∈ Icc 0 R, c_n ≤ n r := by
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, -, -, -⟩ := hH.exists_rho_deriv_lip
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  have hn_c := hH.simple.cont
  have hn_pos : ∀ r ∈ Ioc 0 R, 0 < n r := fun r hr => by
    have hρpos : 0 < r * n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr.1.le, hr.2⟩ hr.1; rwa [rho_zero] at this
    exact pos_of_mul_pos_right hρpos hr.1.le
  have hn0_eq : n 0 = ρ' 0 := by
    have hd0 : HasDerivWithinAt (rho n) (n 0) (Icc 0 R) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have h1 : Tendsto n (𝓝[Icc 0 R \ {0}] 0) (𝓝 (n 0)) :=
        (hn_c 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 sdiff_subset)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [slope_def_field, rho, mul_div_cancel_left₀ _ hr.2]
    have hu := uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩
    exact (hd0.derivWithin hu).symm.trans ((hρd 0 ⟨le_rfl, hR.le⟩).derivWithin hu)
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩ hn_c
  have hpos : 0 < n u₀ := by
    rcases eq_or_lt_of_le hu₀.1 with h0 | hgt
    · rw [← h0, hn0_eq]; exact hρ'pos 0 ⟨le_rfl, hR.le⟩
    · exact hn_pos u₀ ⟨hgt, hu₀.2⟩
  exact ⟨n u₀, hpos, fun r hr => hmin hr⟩

omit [CompleteSpace V] in
/-- Parametrization-invariant order-`m` symmetric tensor geodesic X-ray integral
`I_m T(γ) = ∫₀¹ T(γ t)(γ' t, …, γ' t) / (n(‖γ t‖) ‖γ' t‖)^{m - 1} dt`. -/
def symTensorXRayIntegral (m : ℕ) (n : ℝ → ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ)
    (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    T (γ t) (fun _ : Fin m => γ' t) / (n ‖γ t‖ * ‖γ' t‖) ^ (m - 1)

omit [CompleteSpace V] in
/-- **Exact `(-1)^m` parity under orientation reversal:** `I_m T(c_rev) = (-1)^m I_m T(c)`
(even for `m = 2, 4, …`, odd for `m = 1, 3, …`). -/
theorem symTensorXRayIntegral_reverse {m : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ)
    (c : AdmissibleRadialCurve R x y) :
    symTensorXRayIntegral m n T (reverseCurve c).γ (reverseCurve c).γ' =
      (-1 : ℝ) ^ m * symTensorXRayIntegral m n T c.γ c.γ' := by
  dsimp only [symTensorXRayIntegral, reverseCurve]
  have hneg : ∀ (z v : V),
      T z (fun _ : Fin m => -v) = (-1 : ℝ) ^ m * T z (fun _ : Fin m => v) := fun z v => by
    have hfun : (fun _ : Fin m => -v) = fun _ : Fin m => (-1 : ℝ) • v := by funext _; simp
    rw [hfun, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcongr : ∫ t in (0 : ℝ)..1,
        T (c.γ (1 - t)) (fun _ : Fin m => -c.γ' (1 - t)) /
          (n ‖c.γ (1 - t)‖ * ‖-c.γ' (1 - t)‖) ^ (m - 1) =
      ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ m *
        ((fun s => T (c.γ s) (fun _ : Fin m => c.γ' s) /
          (n ‖c.γ s‖ * ‖c.γ' s‖) ^ (m - 1)) (1 - t)) :=
    intervalIntegral.integral_congr fun t _ => by rw [hneg, norm_neg]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left
      (fun s => T (c.γ s) (fun _ : Fin m => c.γ' s) / (n ‖c.γ s‖ * ‖c.γ' s‖) ^ (m - 1)) 1]
  simp only [sub_self, sub_zero]

omit [CompleteSpace V] in
/-- **Arbitrary-order `m`-linear polarization identity on a subspace `S`:** If a symmetric
`m`-multilinear form `B` over `ℝ` vanishes on the diagonal `B (w, …, w) = 0` for all `w ∈ S`,
then `B u = 0` for every tuple `u : Fin m → V` taking values in `S`. -/
theorem symMultilinear_eq_zero_of_diag_zero {m : ℕ}
    {B : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ}
    (hB_sym : IsSymMultilinear m B) (S : Submodule ℝ V)
    (hdiag : ∀ w ∈ S, B (fun _ : Fin m => w) = 0)
    {u : Fin m → V} (hu : ∀ i : Fin m, u i ∈ S) :
    B u = 0 := by
  have hlhs : ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
      (-1 : ℝ) ^ (m - A.card) * B (fun _ : Fin m => ∑ i ∈ A, u i) = 0 :=
    Finset.sum_eq_zero fun A _ => by
      rw [hdiag _ (S.sum_mem fun i _ => hu i), mul_zero]
  have hexp : ∀ A : Finset (Fin m),
      B (fun _ : Fin m => ∑ i ∈ A, u i) =
        ∑ f : Fin m → Fin m, if (∀ k : Fin m, f k ∈ A) then B (u ∘ f) else 0 := by
    intro A
    have h1 := B.toMultilinearMap.map_sum_finset (A := fun _ : Fin m => A) (g := fun _ i => u i)
    change B (fun _ : Fin m => ∑ i ∈ A, u i) =
      ∑ f : Fin m → Fin m, if (∀ k : Fin m, f k ∈ A) then B (u ∘ f) else 0
    have h2 : ∑ f ∈ Fintype.piFinset (fun _ : Fin m => A), B (fun i => u (f i)) =
        ∑ f : Fin m → Fin m, if (∀ k : Fin m, f k ∈ A) then B (u ∘ f) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f; simp [Fintype.mem_piFinset]
    exact h1.trans h2
  have hswap : ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
      (-1 : ℝ) ^ (m - A.card) * B (fun _ : Fin m => ∑ i ∈ A, u i) =
      ∑ f : Fin m → Fin m,
        (∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => ∀ k : Fin m, f k ∈ A),
          (-1 : ℝ) ^ (m - A.card)) * B (u ∘ f) := by
    simp_rw [hexp, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  have hcoeff : ∀ f : Fin m → Fin m,
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => ∀ k : Fin m, f k ∈ A),
        (-1 : ℝ) ^ (m - A.card) =
      if Function.Bijective f then (1 : ℝ) else 0 := by
    intro f
    let If : Finset (Fin m) := Finset.univ.image f
    let C : Finset (Fin m) := Finset.univ \ If
    have hdisj : Disjoint If C := Finset.disjoint_sdiff
    have hcard_add : If.card + C.card = m := by
      have h1 : If ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have h2 := Finset.card_union_of_disjoint hdisj
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2
      exact h2.symm
    have hbij : ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun A => ∀ k, f k ∈ A),
        (-1 : ℝ) ^ (m - A.card) =
        ∑ D ∈ C.powerset, (-1 : ℝ) ^ (C.card - D.card) := by
      refine Finset.sum_bij' (fun A _ => A \ If) (fun D _ => If ∪ D) ?_ ?_ ?_ ?_ ?_
      · intro A _
        simp only [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_powerset] at hD ⊢
        refine ⟨Finset.subset_univ _, fun k => Finset.mem_union_left D ?_⟩
        exact Finset.mem_image_of_mem f (Finset.mem_univ k)
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        have hsub : If ⊆ A := by
          intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx; exact hA.2 k
        exact Finset.union_sdiff_of_subset hsub
      · intro D hD
        simp only [Finset.mem_powerset] at hD
        exact Finset.union_sdiff_cancel_left (hdisj.mono_right hD)
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        have hsub : If ⊆ A := by
          intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx; exact hA.2 k
        have hc : (A \ If).card = A.card - If.card := Finset.card_sdiff_of_subset hsub
        have hle1 : If.card ≤ A.card := Finset.card_le_card hsub
        have hle2 : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
        congr 1; omega
    rw [hbij]
    have hpow_eval : ∑ D ∈ C.powerset, (-1 : ℝ) ^ (C.card - D.card) =
        if C = ∅ then (1 : ℝ) else 0 := by
      have h1 : (∑ D ∈ C.powerset, (-1 : ℝ) ^ (C.card - D.card)) =
          ∑ D ∈ C.powerset, (1 : ℝ) ^ D.card * (-1 : ℝ) ^ (C.card - D.card) :=
        Finset.sum_congr rfl fun D _ => by simp
      rw [h1]
      have hbin : ∑ D ∈ C.powerset, (1 : ℝ) ^ D.card * (-1 : ℝ) ^ (C.card - D.card) =
          (1 + (-1 : ℝ)) ^ C.card := by
        rw [Finset.sum_powerset_apply_card (f := fun k => (1 : ℝ) ^ k * (-1 : ℝ) ^ (C.card - k)),
          add_pow (1 : ℝ) (-1 : ℝ) C.card]
        exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring
      rw [hbin, add_neg_cancel]
      by_cases hC : C = ∅
      · simp [hC]
      · have hpos : C.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hC)
        simp [hC, zero_pow hpos]
    rw [hpow_eval]
    have hC_iff : C = ∅ ↔ Function.Bijective f := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro hsub
        have hsurj : Function.Surjective f := fun y => by
          have hy : y ∈ If := hsub (Finset.mem_univ y)
          obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hy
          exact ⟨k, hk⟩
        exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
      · intro hbij_f y _
        obtain ⟨k, rfl⟩ := hbij_f.2 y
        exact Finset.mem_image_of_mem f (Finset.mem_univ k)
    by_cases hbf : Function.Bijective f
    · rw [ite_eq_left (hC_iff.2 hbf), ite_eq_left hbf]
    · rw [ite_eq_right (mt hC_iff.1 hbf), ite_eq_right hbf]
  rw [hswap] at hlhs
  simp_rw [hcoeff, ite_mul, one_mul, zero_mul] at hlhs
  have hperm_sum : ∑ f : Fin m → Fin m, (if Function.Bijective f then B (u ∘ f) else 0) =
      (m.factorial : ℝ) * B u := by
    have h1 : ∀ f : Fin m → Fin m,
        (if Function.Bijective f then B (u ∘ f) else 0) =
        (if Function.Bijective f then B u else 0) := fun f => by
      by_cases hf : Function.Bijective f
      · rw [ite_eq_left hf, ite_eq_left hf]; exact hB_sym (Equiv.ofBijective f hf) u
      · rw [ite_eq_right hf, ite_eq_right hf]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_bij : (Finset.univ.filter (fun f : Fin m → Fin m => Function.Bijective f)).card =
        Fintype.card (Equiv.Perm (Fin m)) := by
      refine Finset.card_bij'
        (fun f hf => Equiv.ofBijective f (Finset.mem_filter.1 hf).2)
        (fun σ _ => (σ : Fin m → Fin m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
      · intro _ _; rfl
      · intro σ _; ext x; rfl
    rw [hcard_bij, Fintype.card_perm, Fintype.card_fin]
  rw [hperm_sum] at hlhs
  exact (mul_eq_zero.1 hlhs).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

omit [CompleteSpace V] in
/-- **Algebraic closure of arbitrary-order `m` radial-gauge symmetric tensors:**
At any `x ≠ 0`, if a symmetric `m`-multilinear form `B` annihilates `x` in every slot
(`IsRadialGaugeMultilinear m x B`) AND vanishes on the tangential diagonal `B (w, …, w) = 0`
for all `w ⊥ x`, then `B = 0` identically. -/
theorem symMTensor_eq_zero_of_radial_gauge_and_tan_diag {m : ℕ} {x : V} (hx : x ≠ 0)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ)
    (hB_sym : IsSymMultilinear m B) (hB_rad : IsRadialGaugeMultilinear m x B)
    (hB_tan : ∀ w : V, inner ℝ x w = 0 → B (fun _ : Fin m => w) = 0) :
    B = 0 := by
  have hxsq : inner ℝ x x ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  let S : Submodule ℝ V := (Submodule.span ℝ {x}).orthogonal
  have hmem_S : ∀ w : V, w ∈ S ↔ inner ℝ x w = 0 := fun w => by
    simp only [S, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  ext u
  simp only [zero_apply]
  let α : Fin m → ℝ := fun i => inner ℝ x (u i) / inner ℝ x x
  let w : Fin m → V := fun i => u i - α i • x
  have hw_orth : ∀ i : Fin m, w i ∈ S := fun i => by
    rw [hmem_S]; dsimp only [w, α]
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hxsq, sub_self]
  have hu_eq : ∀ i : Fin m, u i = w i + α i • x := fun i => by dsimp only [w]; abel
  have hstep : ∀ k : ℕ, k ≤ m →
      B (fun i : Fin m => if i.val < k then w i else u i) = B u := by
    intro k hk
    induction k with
    | zero => refine congrArg B ?_; funext i; simp
    | succ k ih =>
      let j : Fin m := ⟨k, hk⟩
      let v_prev : Fin m → V := fun i => if i.val < k then w i else u i
      have hupd_eq : (fun i : Fin m => if i.val < k + 1 then w i else u i) =
          Function.update v_prev j (w j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [j]
        · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
          rw [Function.update_of_ne hij]; dsimp only [v_prev]
          by_cases hlt : i.val < k
          · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
          · rw [ite_eq_right (by omega), ite_eq_right hlt]
      have hv_split : v_prev = Function.update v_prev j (w j + α j • x) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, v_prev, j, lt_irrefl, ite_false]
          exact hu_eq j
        · rw [Function.update_of_ne hij]
      have hadd : B v_prev = B (Function.update v_prev j (w j)) +
          α j * B (Function.update v_prev j x) := by
        conv_lhs => rw [hv_split]
        rw [B.map_update_add, B.map_update_smul, smul_eq_mul]
      have hkill : B (Function.update v_prev j x) = 0 :=
        hB_rad _ ⟨j, Function.update_self j x v_prev⟩
      rw [hkill, mul_zero, add_zero] at hadd
      rw [hupd_eq, ← hadd, ih (Nat.le_of_succ_le hk)]
  have hfull : B w = B u := by
    have h := hstep m le_rfl
    have heq : (fun i : Fin m => if i.val < m then w i else u i) = w := by
      funext i; exact ite_eq_left i.isLt
    rwa [heq] at h
  rw [← hfull]
  exact symMultilinear_eq_zero_of_diag_zero hB_sym S
    (fun z hz => hB_tan z ((hmem_S z).1 hz)) hw_orth

/-! ## Section 2: Conformal Symmetric Covariant Derivative & Clairaut Evaluation -/

omit [CompleteSpace V] in
/-- Conformal Christoffel quadratic form `Γ_x(u, u) = (n'(‖x‖) / n(‖x‖)) • (2 ⟨ω, u⟩ u - ‖u‖² ω)`
for the radial conformal metric `g₀ = n(‖x‖)² |dx|²` (`ω = ‖x‖⁻¹ • x`). -/
def conformalChristoffel (n n' : ℝ → ℝ) (x u : V) : V :=
  (n' ‖x‖ / n ‖x‖) • ((2 * inner ℝ (‖x‖⁻¹ • x) u) • u - (‖u‖ ^ 2) • (‖x‖⁻¹ • x))

omit [CompleteSpace V] in
/-- Conformal symmetric covariant derivative `(d^s_{g₀} v)(x)(u, …, u)` of a `C¹` symmetric
`(k + 1)`-tensor potential `v` evaluated on the diagonal `(u, …, u)` (`k + 2` copies of `u`):
`Dv(x)(u)(u, …, u) - (k + 1) * v(x)(Γ_x(u, u), u, …, u)`. -/
def conformalSymCovDerivDiag (k : ℕ) (n n' : ℝ → ℝ)
    (v : V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ)
    (Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ)
    (x u : V) : ℝ :=
  Dv x u (fun _ : Fin (k + 1) => u) -
    ((k + 1 : ℕ) : ℝ) * v x (Fin.cons (conformalChristoffel n n' x u) (fun _ : Fin k => u))

omit [CompleteSpace V] in
private lemma clairaut_symMTensor_covderiv_gauge_zero
    {n ρ' r_rad : ℝ → ℝ} {R p Φ r_p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p)
    (hΦI : Φ ∈ Ioo 0 (π / 2))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hr_cont : ContinuousOn r_rad (Icc 0 Φ)) (hr_Φ : r_rad Φ = R)
    (hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, r_rad |a| ∈ Icc r_p R)
    (hr_mem_oo : ∀ β ∈ Ioo 0 Φ, r_rad β ∈ Ioo r_p R)
    (hr_deriv_at : ∀ β ∈ Ioo 0 Φ,
      HasDerivAt r_rad (r_rad β * √(rhoE n R (r_rad β) ^ 2 - p ^ 2) / p) β)
    (hRsym'_cont : ContinuousOn
      (fun a => if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)) (Icc (-Φ) Φ))
    (hRsym_deriv : ∀ a ∈ Icc (-Φ) Φ, HasDerivWithinAt (fun b => r_rad |b|)
      (if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)) (Icc (-Φ) Φ) a)
    {k : ℕ} {r₀ : ℝ} (hr₀p : r₀ < r_p)
    {v : V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ}
    {Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ}
    (hv_c : ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hDv_c : ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hv_sym : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsSymMultilinear (k + 1) (v x))
    (hv_d : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x)
    (hv_bdry : ∀ x ∈ Metric.sphere (0 : V) R, v x = 0)
    (c : AdmissibleRadialCurve R
      (R • (Real.cos (-Φ) • u₁ + Real.sin (-Φ) • u₂))
      (R • (Real.cos Φ • u₁ + Real.sin Φ • u₂)))
    (hγ_eq : c.γ = fun t => r_rad |(2 * t - 1) * Φ| •
      (Real.cos ((2 * t - 1) * Φ) • u₁ + Real.sin ((2 * t - 1) * Φ) • u₂))
    (hγ'_eq : c.γ' = fun t => (2 * Φ) •
      ((if 0 ≤ (2 * t - 1) * Φ then
          r_rad ((2 * t - 1) * Φ) * √(rhoE n R (r_rad ((2 * t - 1) * Φ)) ^ 2 - p ^ 2) / p
        else -(r_rad (-((2 * t - 1) * Φ)) *
          √(rhoE n R (r_rad (-((2 * t - 1) * Φ))) ^ 2 - p ^ 2) / p)) •
        (Real.cos ((2 * t - 1) * Φ) • u₁ + Real.sin ((2 * t - 1) * Φ) • u₂) +
        r_rad |(2 * t - 1) * Φ| •
        ((-Real.sin ((2 * t - 1) * Φ)) • u₁ + Real.cos ((2 * t - 1) * Φ) • u₂)))
    (htan_norm : ∀ a ∈ Icc (-Φ) Φ,
      ‖(if 0 ≤ a then r_rad a * √(rhoE n R (r_rad a) ^ 2 - p ^ 2) / p
        else -(r_rad (-a) * √(rhoE n R (r_rad (-a)) ^ 2 - p ^ 2) / p)) •
        (Real.cos a • u₁ + Real.sin a • u₂) +
        r_rad |a| • ((-Real.sin a) • u₁ + Real.cos a • u₂)‖ =
      r_rad |a| * rhoE n R (r_rad |a|) / p)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |(2 * t - 1) * Φ|) ^ 2 / p) * (2 * Φ)) :
    ∫ t in (0 : ℝ)..1,
      conformalSymCovDerivDiag k n (fun r => (r * ρ' r - rho n r) / r ^ 2) v Dv (c.γ t) (c.γ' t) /
        (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (k + 1) = 0 := by
  let hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  let R_sym : ℝ → ℝ := fun a => r_rad |a|
  let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  let tan_v : ℝ → V := fun a => R_sym' a • u_dir a + R_sym a • w_dir a
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => (orthonormal_rot_frame hu₁ hu₂ hu₁₂ a).1
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 :=
    fun a => (orthonormal_rot_frame hu₁ hu₂ hu₁₂ a).2.2
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have hρa_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < rhoE n R (R_sym a) := fun a ha => by
    have hr_m := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_m.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_m.2⟩
    rw [rhoE_eq hrI]
    exact hp0.trans_le (by rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hr_m.1)
  let e_unit : ℝ → V := fun a => (p / rhoE n R (R_sym a) ^ 2) • tan_v a
  let Φ_pot : ℝ → ℝ := fun a => v (R_sym a • u_dir a) (fun _ : Fin (k + 1) => e_unit a)
  let G_cov : ℝ → ℝ := fun a =>
    conformalSymCovDerivDiag k n n' v Dv (R_sym a • u_dir a) (tan_v a) /
      (rhoE n R (R_sym a) ^ 2 / p) ^ (k + 1)
  have hγa_c : ContinuousOn (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ) := hRc.smul huc
  have hγa_ann : MapsTo (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact (hRsym_mem a ha).2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm]
         exact not_lt.2 (hr₀p.le.trans (hRsym_mem a ha).1)⟩
  have htan_c : ContinuousOn tan_v (Icc (-Φ) Φ) := (hRsym'_cont.smul huc).add (hRc.smul hwc)
  have hρE_Rc : ContinuousOn (fun a => rhoE n R (R_sym a)) (Icc (-Φ) Φ) :=
    hcE.comp_continuousOn hRc
  have heu_c : ContinuousOn e_unit (Icc (-Φ) Φ) :=
    (continuousOn_const.div (hρE_Rc.pow 2)
      fun a ha => pow_ne_zero 2 (hρa_pos a ha).ne').smul htan_c
  have hΦ_pot_c : ContinuousOn Φ_pot (Icc (-Φ) Φ) :=
    (continuous_cmm_uncurry (k + 1)).comp_continuousOn
      ((hv_c.comp hγa_c hγa_ann).prodMk (continuousOn_pi.2 fun _ => heu_c))
  have hG_cov_c : ContinuousOn G_cov (Icc (-Φ) Φ) := by
    have hDv_a : ContinuousOn (fun a => Dv (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
      hDv_c.comp hγa_c hγa_ann
    have hv_a : ContinuousOn (fun a => v (R_sym a • u_dir a)) (Icc (-Φ) Φ) :=
      hv_c.comp hγa_c hγa_ann
    have hterm1 : ContinuousOn
        (fun a => Dv (R_sym a • u_dir a) (tan_v a) (fun _ : Fin (k + 1) => tan_v a))
        (Icc (-Φ) Φ) :=
      (continuous_cmm_uncurry (k + 1)).comp_continuousOn
        ((hDv_a.clm_apply htan_c).prodMk (continuousOn_pi.2 fun _ => htan_c))
    have hnr_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < n (R_sym a) := fun a ha => by
      have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
      have h1 := hρa_pos a ha
      rw [rhoE_eq ⟨hr0.le, (hRsym_mem a ha).2⟩, rho] at h1
      exact (mul_pos_iff_of_pos_left hr0).1 h1
    have hchr_c : ContinuousOn
        (fun a => conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a)) (Icc (-Φ) Φ) := by
      have hn_a : ContinuousOn (fun a => n (R_sym a)) (Icc (-Φ) Φ) :=
        hn.comp hRc fun a ha => ⟨(hrp.1.trans_le (hRsym_mem a ha).1).le, (hRsym_mem a ha).2⟩
      have hρ'_a : ContinuousOn (fun a => ρ' (R_sym a)) (Icc (-Φ) Φ) :=
        hρ'c.comp hRc fun a ha => ⟨(hrp.1.trans_le (hRsym_mem a ha).1).le, (hRsym_mem a ha).2⟩
      have hn'_a : ContinuousOn (fun a => n' (R_sym a)) (Icc (-Φ) Φ) := by
        refine (((hRc.mul hρ'_a).sub hρE_Rc).div (hRc.pow 2)
          (fun a ha => pow_ne_zero 2 (hrp.1.trans_le (hRsym_mem a ha).1).ne')).congr
          fun a ha => ?_
        dsimp only [n', Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [rhoE_eq ⟨(hrp.1.trans_le (hRsym_mem a ha).1).le, (hRsym_mem a ha).2⟩]
      have hratio_c : ContinuousOn (fun a => n' (R_sym a) / n (R_sym a)) (Icc (-Φ) Φ) :=
        hn'_a.div hn_a fun a ha => (hnr_pos a ha).ne'
      have hvec_c : ContinuousOn
          (fun a => (2 * inner ℝ (u_dir a) (tan_v a)) • tan_v a -
            (‖tan_v a‖ ^ 2) • u_dir a) (Icc (-Φ) Φ) :=
        ((continuousOn_const.mul (huc.inner htan_c)).smul htan_c).sub
          ((htan_c.norm.pow 2).smul huc)
      refine (hratio_c.smul hvec_c).congr fun a ha => ?_
      have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
      have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      have hω : ‖R_sym a • u_dir a‖⁻¹ • (R_sym a • u_dir a) = u_dir a := by
        rw [hnrm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      dsimp only [conformalChristoffel]
      change _ = (n' (R_sym a) / n (R_sym a)) •
        ((2 * inner ℝ (u_dir a) (tan_v a)) • tan_v a - ‖tan_v a‖ ^ 2 • u_dir a)
      rw [hω, hnrm]
    have hcons_c : ContinuousOn
        (fun a => Fin.cons (α := fun _ : Fin (k + 1) => V)
          (conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))
          (fun _ : Fin k => tan_v a)) (Icc (-Φ) Φ) :=
      continuousOn_pi.2 fun i => by
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.cons_zero] using hchr_c
        · intro _; simpa only [Fin.cons_succ] using htan_c
    have hterm2 : ContinuousOn
        (fun a => ((k + 1 : ℕ) : ℝ) * v (R_sym a • u_dir a)
          (Fin.cons (conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))
            (fun _ : Fin k => tan_v a))) (Icc (-Φ) Φ) :=
      continuousOn_const.mul ((continuous_cmm_uncurry (k + 1)).comp_continuousOn
        (hv_a.prodMk hcons_c))
    exact (hterm1.sub hterm2).div (((hρE_Rc.pow 2).div_const p).pow (k + 1))
      fun a ha => pow_ne_zero _ (div_ne_zero (pow_ne_zero 2 (hρa_pos a ha).ne') hp0.ne')
  have hbranch_d : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ a : ℝ, s * a ∈ Ioo 0 Φ →
      HasDerivAt Φ_pot (G_cov a) a := by
    intro s hs a ha
    have ha_abs : |a| = s * a := by
      rcases hs with rfl | rfl
      · rw [one_mul] at ha ⊢; exact abs_of_pos ha.1
      · rw [neg_one_mul] at ha ⊢; exact abs_of_neg (by linarith [ha.1])
    have ha_Ioo : a ∈ Ioo (-Φ) Φ := by
      rcases hs with rfl | rfl
      · rw [one_mul] at ha; exact ⟨by linarith [ha.1, hΦI.1], ha.2⟩
      · rw [neg_one_mul] at ha; exact ⟨by linarith [ha.2], by linarith [ha.1, hΦI.1]⟩
    have ha_Icc : a ∈ Icc (-Φ) Φ := Ioo_subset_Icc_self ha_Ioo
    have hr_oo : r_rad (s * a) ∈ Ioo r_p R := hr_mem_oo (s * a) ha
    have hr0 : 0 < r_rad (s * a) := hrp.1.trans hr_oo.1
    have hrI : r_rad (s * a) ∈ Icc 0 R := ⟨hr0.le, hr_oo.2.le⟩
    have hρ_gt : p < rho n (r_rad (s * a)) := by
      rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr_oo.1
    have hρpos : 0 < rho n (r_rad (s * a)) := hp0.trans hρ_gt
    have hn_pos : 0 < n (r_rad (s * a)) := (mul_pos_iff_of_pos_left hr0).1 hρpos
    have hnhds : ∀ᶠ θ in 𝓝 a, s * θ ∈ Ioo 0 Φ :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds ha.1 ha.2)
    let e_cov : ℝ → V := fun θ =>
      ((s * √(rhoE n R (r_rad (s * θ)) ^ 2 - p ^ 2)) / r_rad (s * θ)) • u_dir θ +
        (p / r_rad (s * θ)) • w_dir θ
    have heu_ev : e_unit =ᶠ[𝓝 a] fun θ => (n (r_rad (s * θ)) ^ 2)⁻¹ • e_cov θ := by
      filter_upwards [hnhds] with θ hθ
      have hθ_abs : |θ| = s * θ := by
        rcases hs with rfl | rfl
        · rw [one_mul] at hθ ⊢; exact abs_of_pos hθ.1
        · rw [neg_one_mul] at hθ ⊢; exact abs_of_neg (by linarith [hθ.1])
      have hθr_oo := hr_mem_oo (s * θ) hθ
      have hθr0 : 0 < r_rad (s * θ) := hrp.1.trans hθr_oo.1
      have hθrI : r_rad (s * θ) ∈ Icc 0 R := ⟨hθr0.le, hθr_oo.2.le⟩
      have hθρpos : 0 < rho n (r_rad (s * θ)) :=
        hp0.trans (by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hθrI hθr_oo.1)
      have hθn_pos : 0 < n (r_rad (s * θ)) := (mul_pos_iff_of_pos_left hθr0).1 hθρpos
      have hR'eq : R_sym' θ = s * g_rad (r_rad (s * θ)) := by
        dsimp only [R_sym']
        rcases hs with rfl | rfl
        · rw [one_mul] at hθ; rw [ite_eq_left hθ.1.le, one_mul, one_mul]
        · rw [neg_one_mul] at hθ ⊢; rw [ite_eq_right (not_le.2 (by linarith [hθ.1]))]; ring
      dsimp only [e_unit, tan_v, R_sym, e_cov]
      rw [hθ_abs, hR'eq, rhoE_eq hθrI,
        smul_add (p / rho n (r_rad (s * θ)) ^ 2), smul_add ((n (r_rad (s * θ)) ^ 2)⁻¹),
        smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; dsimp only [g_rad]; rw [rhoE_eq hθrI, rho]
        field_simp [hp0.ne', hθr0.ne', hθn_pos.ne']
      · congr 1; rw [rho]; field_simp [hp0.ne', hθr0.ne', hθn_pos.ne']
    have hrad_d : HasDerivAt (fun θ => r_rad (s * θ)) (s * g_rad (r_rad (s * a))) a := by
      have h1 := (hr_deriv_at (s * a) ha).comp a ((hasDerivAt_id' a).const_mul s)
      exact h1.congr_deriv (by ring)
    have hn_at : HasDerivAt n (n' (r_rad (s * a))) (r_rad (s * a)) :=
      hasDerivAt_index_of_rho_deriv hr0 hr_oo.2 hρd
    have hnsq_inv_d : HasDerivAt (fun θ => (n (r_rad (s * θ)) ^ 2)⁻¹)
        ((-2 * n' (r_rad (s * a)) / n (r_rad (s * a)) ^ 3) * (s * g_rad (r_rad (s * a)))) a := by
      have h1 := (hn_at.comp a hrad_d).pow 2
      have h2 := h1.inv (pow_ne_zero 2 hn_pos.ne')
      refine h2.congr_deriv ?_
      dsimp only [Pi.pow_apply, Function.comp_apply]
      field_simp [hn_pos.ne']; ring
    have hecov_d := fermat_clairaut_branch_deriv (u₁ := u₁) (u₂ := u₂) hp0 hrp hρd hm hρrp
      (fun _ => rfl) hr_mem_oo hr_deriv_at s hs ha
    have heu_d : HasDerivAt e_unit
        ((-(p / rho n (r_rad (s * a)) ^ 2)) •
          conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a)) a := by
      refine ((hnsq_inv_d.smul hecov_d).congr_of_eventuallyEq heu_ev).congr_deriv ?_
      have hRa : R_sym a = r_rad (s * a) := by dsimp only [R_sym]; rw [ha_abs]
      have hR'a : R_sym' a = s * g_rad (r_rad (s * a)) := by
        dsimp only [R_sym']
        rcases hs with rfl | rfl
        · rw [one_mul] at ha; rw [ite_eq_left ha.1.le, one_mul, one_mul]
        · rw [neg_one_mul] at ha ⊢; rw [ite_eq_right (not_le.2 (by linarith [ha.1]))]; ring
      have htan_norm_a : ‖tan_v a‖ = r_rad (s * a) * rho n (r_rad (s * a)) / p := by
        have hRa' : r_rad |a| = r_rad (s * a) := hRa
        have h1 := htan_norm a ha_Icc
        change ‖tan_v a‖ = r_rad |a| * rhoE n R (r_rad |a|) / p at h1
        rwa [hRa', rhoE_eq hrI] at h1
      have hnrm : ‖R_sym a • u_dir a‖ = r_rad (s * a) := by
        rw [hRa, norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      have hω : ‖R_sym a • u_dir a‖⁻¹ • (R_sym a • u_dir a) = u_dir a := by
        rw [hnrm, hRa, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      have hin : inner ℝ (u_dir a) (tan_v a) = s * g_rad (r_rad (s * a)) := by
        dsimp only [tan_v]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu_norm, huw_orth, mul_zero, add_zero, one_pow, mul_one, hR'a]
      have hecov_eq : e_cov a = (p / r_rad (s * a) ^ 2) • tan_v a := by
        dsimp only [e_cov, tan_v]
        rw [hRa, hR'a, smul_add (p / r_rad (s * a) ^ 2), smul_smul, smul_smul]
        congr 1
        · congr 1; dsimp only [g_rad]; field_simp [hp0.ne', hr0.ne']
        · congr 1; field_simp [hr0.ne']
      dsimp only [conformalChristoffel]
      rw [hω, hnrm, hin, htan_norm_a]
      change (n (r_rad (s * a)) ^ 2)⁻¹ •
          (n' (r_rad (s * a)) * (r_rad (s * a) * rho n (r_rad (s * a)) / p)) • u_dir a +
          ((-2 * n' (r_rad (s * a)) / n (r_rad (s * a)) ^ 3) * (s * g_rad (r_rad (s * a)))) •
            e_cov a = _
      rw [hecov_eq, smul_smul, smul_smul]
      have hc1 : (n (r_rad (s * a)) ^ 2)⁻¹ *
            (n' (r_rad (s * a)) * (r_rad (s * a) * rho n (r_rad (s * a)) / p)) =
          (p / rho n (r_rad (s * a)) ^ 2) * (n' (r_rad (s * a)) / n (r_rad (s * a))) *
            (r_rad (s * a) * rho n (r_rad (s * a)) / p) ^ 2 := by
        rw [rho]; field_simp [hp0.ne', hr0.ne', hn_pos.ne']
      have hc2 : (-2 * n' (r_rad (s * a)) / n (r_rad (s * a)) ^ 3) *
            (s * g_rad (r_rad (s * a))) * (p / r_rad (s * a) ^ 2) =
          -(p / rho n (r_rad (s * a)) ^ 2) * (n' (r_rad (s * a)) / n (r_rad (s * a))) *
            (2 * (s * g_rad (r_rad (s * a)))) := by
        rw [rho]; field_simp [hp0.ne', hr0.ne', hn_pos.ne']
      rw [hc1, hc2]; module
    have hpos_d : HasDerivAt (fun θ => R_sym θ • u_dir θ) (tan_v a) a := by
      have hR_at : HasDerivAt R_sym (R_sym' a) a :=
        (hRsym_deriv a ha_Icc).hasDerivAt (Icc_mem_nhds ha_Ioo.1 ha_Ioo.2)
      have hu_at : HasDerivAt u_dir (w_dir a) a :=
        ((Real.hasDerivAt_cos a).smul_const u₁).add ((Real.hasDerivAt_sin a).smul_const u₂)
      exact (hR_at.smul hu_at).congr_deriv (add_comm _ _)
    have hpos_open : R_sym a • u_dir a ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀ := by
      have hRa : R_sym a = r_rad (s * a) := by dsimp only [R_sym]; rw [ha_abs]
      have hnrm : ‖R_sym a • u_dir a‖ = r_rad (s * a) := by
        rw [hRa, norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_ball, dist_zero_right, hnrm]; exact hr_oo.2,
        by rw [Metric.mem_closedBall, dist_zero_right, hnrm, not_le]; exact hr₀p.trans hr_oo.1⟩
    have hv_comp : HasDerivAt (fun θ => v (R_sym θ • u_dir θ))
        (Dv (R_sym a • u_dir a) (tan_v a)) a :=
      (hv_d (R_sym a • u_dir a) hpos_open).comp_hasDerivAt a hpos_d
    have hΦ_fd := hv_comp.hasFDerivAt.continuousMultilinearMap_apply
      (g := fun (_ : Fin (k + 1)) θ => e_unit θ)
      (fun _ => heu_d.hasFDerivAt)
    have hΦ_d := hΦ_fd.hasDerivAt
    refine hΦ_d.congr_deriv ?_
    have hRa : R_sym a = r_rad (s * a) := by dsimp only [R_sym]; rw [ha_abs]
    have hρE_eq : rhoE n R (R_sym a) = rho n (r_rad (s * a)) := by rw [hRa, rhoE_eq hrI]
    set lam : ℝ := p / rho n (r_rad (s * a)) ^ 2
    have hlam_eq : p / rhoE n R (R_sym a) ^ 2 = lam := by rw [hρE_eq]
    have hterm1_eq : Dv (R_sym a • u_dir a) (tan_v a) (fun _ : Fin (k + 1) => e_unit a) =
        lam ^ (k + 1) * Dv (R_sym a • u_dir a) (tan_v a) (fun _ : Fin (k + 1) => tan_v a) := by
      dsimp only [e_unit]
      rw [hlam_eq, ContinuousMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hterm2_i : ∀ i : Fin (k + 1),
        v (R_sym a • u_dir a) (Function.update (fun _ : Fin (k + 1) => e_unit a) i
          ((-lam) • conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))) =
        -(lam ^ (k + 1) * v (R_sym a • u_dir a)
          (Fin.cons (conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))
            (fun _ : Fin k => tan_v a))) := by
      intro i
      let w_chr := conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a)
      have hsym_swap :
          v (R_sym a • u_dir a) (Function.update (fun _ : Fin (k + 1) => e_unit a) i
            ((-lam) • w_chr)) =
          v (R_sym a • u_dir a) (Fin.cons ((-lam) • w_chr) (fun _ : Fin k => e_unit a)) := by
        have h := hv_sym (R_sym a • u_dir a) (hγa_ann ha_Icc) (Equiv.swap (0 : Fin (k + 1)) i)
          (Function.update (fun _ : Fin (k + 1) => e_unit a) i ((-lam) • w_chr))
        rw [← h]
        congr 1; funext j
        refine Fin.cases ?_ ?_ j
        · simp [Function.comp_apply]
        · intro j'
          simp only [Fin.cons_succ, Function.comp_apply]
          have hne : Equiv.swap (0 : Fin (k + 1)) i j'.succ ≠ i := by
            intro heq
            have h1 := Equiv.swap_apply_left (0 : Fin (k + 1)) i
            have : j'.succ = 0 := (Equiv.swap (0 : Fin (k + 1)) i).injective (heq.trans h1.symm)
            exact Fin.succ_ne_zero j' this
          rw [Function.update_of_ne hne]
      rw [hsym_swap]
      have hcons_smul :
          Fin.cons (α := fun _ : Fin (k + 1) => V) ((-lam) • w_chr) (fun _ : Fin k => e_unit a) =
          fun j : Fin (k + 1) =>
            (Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (-lam) (fun _ : Fin k => lam) j) •
              (Fin.cons (α := fun _ : Fin (k + 1) => V) w_chr (fun _ : Fin k => tan_v a) j) := by
        funext j; refine Fin.cases ?_ ?_ j
        · simp
        · intro j'; simp [e_unit, hlam_eq]
      rw [hcons_smul, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      rw [pow_succ']; ring
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [hterm1_eq]
    simp_rw [hterm2_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [G_cov, conformalSymCovDerivDiag]
    rw [hρE_eq]
    dsimp only [lam]
    have hinv : (p / rho n (r_rad (s * a)) ^ 2) ^ (k + 1) =
        1 / (rho n (r_rad (s * a)) ^ 2 / p) ^ (k + 1) := by
      rw [div_pow, div_pow]; field_simp [hp0.ne', hρpos.ne']
    rw [hinv]; ring
  have hcongr_int : ∫ t in (0 : ℝ)..1,
      conformalSymCovDerivDiag k n n' v Dv (c.γ t) (c.γ' t) /
        (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (k + 1) =
      ∫ t in (0 : ℝ)..1, (G_cov ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    set a := α t with ha_eq
    have ha := hα_mem t ht
    have hρpos := hρa_pos a ha
    have hchr_smul : conformalChristoffel n n' (R_sym a • u_dir a) ((2 * Φ) • tan_v a) =
        (2 * Φ) ^ 2 • conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a) := by
      have h2Φ : 0 ≤ 2 * Φ := by linarith [hΦI.1]
      dsimp only [conformalChristoffel]
      rw [inner_smul_right, norm_smul (2 * Φ), Real.norm_of_nonneg h2Φ, mul_pow]
      module
    have hdiag_smul : conformalSymCovDerivDiag k n n' v Dv (R_sym a • u_dir a)
          ((2 * Φ) • tan_v a) =
        (2 * Φ) ^ (k + 2) *
          conformalSymCovDerivDiag k n n' v Dv (R_sym a • u_dir a) (tan_v a) := by
      dsimp only [conformalSymCovDerivDiag]
      rw [map_smul, smul_apply, ContinuousMultilinearMap.map_smul_univ, hchr_smul]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hcons_smul :
          Fin.cons (α := fun _ : Fin (k + 1) => V)
            ((2 * Φ) ^ 2 • conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))
            (fun _ : Fin k => (2 * Φ) • tan_v a) =
          fun j : Fin (k + 1) =>
            (Fin.cons (α := fun _ : Fin (k + 1) => ℝ) ((2 * Φ) ^ 2) (fun _ : Fin k => 2 * Φ) j) •
              (Fin.cons (α := fun _ : Fin (k + 1) => V)
                (conformalChristoffel n n' (R_sym a • u_dir a) (tan_v a))
                (fun _ : Fin k => tan_v a) j) := by
        funext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hcons_smul, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    rw [hspeed t ht, hγ_eq, hγ'_eq]
    change conformalSymCovDerivDiag k n n' v Dv (R_sym a • u_dir a) ((2 * Φ) • tan_v a) /
        ((rhoE n R (R_sym a) ^ 2 / p) * (2 * Φ)) ^ (k + 1) = _
    have hpow : (2 * Φ) ^ (k + 2) = (2 * Φ) ^ (k + 1) * (2 * Φ) := pow_succ (2 * Φ) (k + 1)
    rw [hdiag_smul, hpow, mul_pow (rhoE n R (R_sym a) ^ 2 / p)]
    dsimp only [Function.comp_apply, G_cov]
    rw [← ha_eq]
    field_simp [hp0.ne', hρpos.ne', hΦI.1.ne']
  rw [hcongr_int]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := G_cov) (a := 0) (b := 1)
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
  have hiL := (hG_cov_c.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
    (μ := volume) (neg_nonpos.2 hΦI.1.le)
  have hiR := (hG_cov_c.mono (Icc_subset_Icc_left
    (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc (μ := volume) hΦI.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hftcL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_nonpos.2 hΦI.1.le)
    (hΦ_pot_c.mono (Icc_subset_Icc_right hΦI.1.le))
    (fun a ha => hbranch_d (-1) (Or.inr rfl) a ⟨by linarith [ha.2], by linarith [ha.1]⟩) hiL
  have hftcR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΦI.1.le
    (hΦ_pot_c.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le)))
    (fun a ha => hbranch_d 1 (Or.inl rfl) a ⟨by linarith [ha.1], by linarith [ha.2]⟩) hiR
  have hx : ‖R • u_dir (-Φ)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hy : ‖R • u_dir Φ‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hbdryL : Φ_pot (-Φ) = 0 := by
    dsimp only [Φ_pot, R_sym]
    rw [abs_neg, abs_of_pos hΦI.1, hr_Φ, hv_bdry _ (by simpa [Metric.mem_sphere] using hx)]
    simp
  have hbdryR : Φ_pot Φ = 0 := by
    dsimp only [Φ_pot, R_sym]
    rw [abs_of_pos hΦI.1, hr_Φ, hv_bdry _ (by simpa [Metric.mem_sphere] using hy)]
    simp
  rw [hftcL, hftcR, hbdryL, hbdryR]; ring

omit [CompleteSpace V] in
private lemma clairaut_symMTensor_polar_eval
    {n r_rad ψ f_ψ : ℝ → ℝ} {R p Φ r_p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R)) (hm : StrictMonoOn (rho n) (Icc 0 R))
    (hp0 : 0 < p) (hrp : r_p ∈ Ioo 0 R) (hρrp : rho n r_p = p) (hΦI : Φ ∈ Ioo 0 (π / 2))
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0)
    (hfψdef : f_ψ = fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
    (hψ_0 : ψ r_p = 0) (hψ_R : ψ R = Φ) (hψ_cont : ContinuousOn ψ (Icc r_p R))
    (hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r)
    (hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r) (hψ_mono : StrictMonoOn ψ (Icc r_p R))
    (hr_cont : ContinuousOn r_rad (Icc 0 Φ)) (hrr_inv : ∀ r ∈ Icc r_p R, r_rad (ψ r) = r)
    (hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, r_rad |a| ∈ Icc r_p R)
    (c : AdmissibleRadialCurve R
      (R • (Real.cos (-Φ) • u₁ + Real.sin (-Φ) • u₂))
      (R • (Real.cos Φ • u₁ + Real.sin Φ • u₂)))
    (hγ_eq : c.γ = fun t => r_rad |(2 * t - 1) * Φ| •
      (Real.cos ((2 * t - 1) * Φ) • u₁ + Real.sin ((2 * t - 1) * Φ) • u₂))
    (hγ'_eq : c.γ' = fun t => (2 * Φ) •
      ((if 0 ≤ (2 * t - 1) * Φ then
          r_rad ((2 * t - 1) * Φ) * √(rhoE n R (r_rad ((2 * t - 1) * Φ)) ^ 2 - p ^ 2) / p
        else -(r_rad (-((2 * t - 1) * Φ)) *
          √(rhoE n R (r_rad (-((2 * t - 1) * Φ))) ^ 2 - p ^ 2) / p)) •
        (Real.cos ((2 * t - 1) * Φ) • u₁ + Real.sin ((2 * t - 1) * Φ) • u₂) +
        r_rad |(2 * t - 1) * Φ| •
        ((-Real.sin ((2 * t - 1) * Φ)) • u₁ + Real.cos ((2 * t - 1) * Φ) • u₂)))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (r_rad |(2 * t - 1) * Φ|) ^ 2 / p) * (2 * Φ))
    {m : ℕ} (hm1 : 1 ≤ m) {r₀ : ℝ} (hr₀p : r₀ < r_p)
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ}
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear m x (T x)) :
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    symTensorXRayIntegral m n T c.γ c.γ' =
      p ^ m * ∫ r in Ioo r_p R,
        r ^ (m - 1) * (T (r • u_dir (ψ r)) (fun _ => w_dir (ψ r)) +
          T (r • u_dir (-(ψ r))) (fun _ => w_dir (-(ψ r)))) /
          (rhoE n R r ^ (2 * (m - 1)) * √(rhoE n R r ^ 2 - p ^ 2)) := by
  dsimp only
  let hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  let g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p
  let R_sym : ℝ → ℝ := fun a => r_rad |a|
  let R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  let tan_v : ℝ → V := fun a => R_sym' a • u_dir a + R_sym a • w_dir a
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => (orthonormal_rot_frame hu₁ hu₂ hu₁₂ a).1
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have hρa_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < rhoE n R (R_sym a) := fun a ha => by
    have hr_m := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_m.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_m.2⟩
    rw [rhoE_eq hrI]
    exact hp0.trans_le (by rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hr_m.1)
  have hγa_c : ContinuousOn (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ) := hRc.smul huc
  have hγa_ann : MapsTo (fun a => R_sym a • u_dir a) (Icc (-Φ) Φ)
      (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun a ha => by
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hnrm : ‖R_sym a • u_dir a‖ = R_sym a := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact (hRsym_mem a ha).2,
      by rw [Metric.mem_ball, dist_zero_right, hnrm]
         exact not_lt.2 (hr₀p.le.trans (hRsym_mem a ha).1)⟩
  let GT : ℝ → ℝ := fun a =>
    (p ^ (m - 1) * R_sym a ^ m / rhoE n R (R_sym a) ^ (2 * (m - 1))) *
      T (R_sym a • u_dir a) (fun _ : Fin m => w_dir a)
  have hGT_cont : ContinuousOn GT (Icc (-Φ) Φ) := by
    have hρE_Rc : ContinuousOn (fun a => rhoE n R (R_sym a)) (Icc (-Φ) Φ) :=
      hcE.comp_continuousOn hRc
    have hc1 : ContinuousOn
        (fun a => p ^ (m - 1) * R_sym a ^ m / rhoE n R (R_sym a) ^ (2 * (m - 1)))
        (Icc (-Φ) Φ) :=
      (continuousOn_const.mul (hRc.pow m)).div (hρE_Rc.pow (2 * (m - 1)))
        fun a ha => pow_ne_zero _ (hρa_pos a ha).ne'
    have hT_eval : ContinuousOn (fun a => T (R_sym a • u_dir a) (fun _ : Fin m => w_dir a))
        (Icc (-Φ) Φ) :=
      (continuous_cmm_uncurry m).comp_continuousOn
        ((hT_cont.comp hγa_c hγa_ann).prodMk (continuousOn_pi.2 fun _ => hwc))
    exact hc1.mul hT_eval
  have htan_kill : ∀ a ∈ Icc (-Φ) Φ,
      T (R_sym a • u_dir a) (fun _ : Fin m => tan_v a) =
        R_sym a ^ m * T (R_sym a • u_dir a) (fun _ : Fin m => w_dir a) := by
    intro a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le (hRsym_mem a ha).1
    have hkill_u : ∀ (u : Fin m → V), (∃ i, u i = u_dir a) →
        T (R_sym a • u_dir a) u = 0 := by
      intro u ⟨i, hi⟩
      have h0 := hT_rad (R_sym a • u_dir a) (hγa_ann ha)
        (Function.update u i (R_sym a • u_dir a)) ⟨i, Function.update_self _ _ _⟩
      rw [ContinuousMultilinearMap.map_update_smul, smul_eq_mul] at h0
      have hu_eq : Function.update u i (u_dir a) = u := by rw [← hi, Function.update_eq_self]
      rw [hu_eq] at h0
      exact (mul_eq_zero.1 h0).resolve_left hr0.ne'
    have hstep : ∀ k : ℕ, k ≤ m →
        T (R_sym a • u_dir a) (fun i : Fin m =>
          if i.val < k then R_sym a • w_dir a else tan_v a) =
        T (R_sym a • u_dir a) (fun _ : Fin m => tan_v a) := by
      intro k hk
      induction k with
      | zero => refine congrArg (T _) ?_; funext _; simp
      | succ k ih =>
        let j : Fin m := ⟨k, hk⟩
        let v_prev : Fin m → V := fun i => if i.val < k then R_sym a • w_dir a else tan_v a
        have hupd : (fun i : Fin m => if i.val < k + 1 then R_sym a • w_dir a else tan_v a) =
            Function.update v_prev j (R_sym a • w_dir a) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [j]
          · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
            rw [Function.update_of_ne hij]; dsimp only [v_prev]
            by_cases hlt : i.val < k
            · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
            · rw [ite_eq_right (by omega), ite_eq_right hlt]
        have hsp : v_prev =
            Function.update v_prev j (R_sym' a • u_dir a + R_sym a • w_dir a) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [v_prev, j, tan_v]
          · rw [Function.update_of_ne hij]
        have hadd : T (R_sym a • u_dir a) v_prev =
            R_sym' a * T (R_sym a • u_dir a) (Function.update v_prev j (u_dir a)) +
              T (R_sym a • u_dir a) (Function.update v_prev j (R_sym a • w_dir a)) := by
          conv_lhs => rw [hsp]
          rw [ContinuousMultilinearMap.map_update_add,
            ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
        rw [hkill_u _ ⟨j, Function.update_self _ _ _⟩, mul_zero, zero_add] at hadd
        rw [hupd, ← hadd, ih (Nat.le_of_succ_le hk)]
    have hfull := hstep m le_rfl
    have heq : (fun i : Fin m => if i.val < m then R_sym a • w_dir a else tan_v a) =
        fun _ : Fin m => R_sym a • w_dir a := by funext i; exact ite_eq_left i.isLt
    rw [heq] at hfull
    rw [← hfull, ContinuousMultilinearMap.map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold symTensorXRayIntegral
  have h1 : ∫ t in (0 : ℝ)..1,
      T (c.γ t) (fun _ : Fin m => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (m - 1) =
      ∫ t in (0 : ℝ)..1, (GT ∘ α) t * (2 * Φ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    set a := α t with ha_eq
    have ha := hα_mem t ht
    have hρpos := hρa_pos a ha
    have hsm : T (R_sym a • u_dir a) (fun _ : Fin m => (2 * Φ) • tan_v a) =
        (2 * Φ) ^ m * (R_sym a ^ m * T (R_sym a • u_dir a) (fun _ : Fin m => w_dir a)) := by
      rw [ContinuousMultilinearMap.map_smul_univ, htan_kill a ha]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hspeed t ht, hγ_eq, hγ'_eq]
    change T (R_sym a • u_dir a) (fun _ : Fin m => (2 * Φ) • tan_v a) /
        ((rhoE n R (R_sym a) ^ 2 / p) * (2 * Φ)) ^ (m - 1) = _
    rw [hsm]
    dsimp only [Function.comp_apply, GT]
    rw [← ha_eq]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
    have hΦpow : (2 * Φ) ^ m = (2 * Φ) ^ (m - 1) * (2 * Φ) := by
      conv_lhs => rw [hm_eq, pow_succ]
    have hden_pow : (rhoE n R (R_sym a) ^ 2 / p * (2 * Φ)) ^ (m - 1) =
        rhoE n R (R_sym a) ^ (2 * (m - 1)) / p ^ (m - 1) * (2 * Φ) ^ (m - 1) := by
      rw [mul_pow, div_pow, ← pow_mul]
    set tv := T (R_sym a • u_dir a) (fun _ : Fin m => w_dir a)
    rw [hΦpow, hden_pow]
    field_simp [hp0.ne', hρpos.ne', hΦI.1.ne']
  rw [h1]
  have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := α) (f' := fun _ => 2 * Φ) (g := GT) (a := 0) (b := 1)
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      convert this using 1; ring)
    (fun _ _ => by linarith [hΦI.1])
  rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
  have hiL := (hGT_cont.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
    (μ := volume) (neg_nonpos.2 hΦI.1.le)
  have hiR := (hGT_cont.mono (Icc_subset_Icc_left
    (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc (μ := volume) hΦI.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
  have hflip : ∫ a in (-Φ)..0, GT a = ∫ a in (0 : ℝ)..Φ, GT (-a) := by
    have h1' : ∫ a in (-Φ)..0, GT a =
        -(∫ a in (-Φ)..0, ((fun u => GT (-u)) ∘ fun a => -a) a * (-1)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun a _ => by simp
    rw [h1']
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := fun u => GT (-u))
      (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
      (fun _ _ => by norm_num)
    rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
  rw [hflip]
  have hiL' : IntervalIntegrable (fun a => GT (-a)) volume 0 Φ :=
    ((hGT_cont.comp continuousOn_neg fun a ha =>
      ⟨by linarith [ha.2], by linarith [ha.1, hΦI.1]⟩).mono
      (Icc_subset_Icc_left le_rfl)).intervalIntegrable_of_Icc (μ := volume) hΦI.1.le
  rw [← intervalIntegral.integral_add hiL' hiR]
  have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := f_ψ) (g := fun a => GT (-a) + GT a) (a := r_p) (b := R)
    (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
    (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                    exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
    (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                    exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
  rw [hψ_0, hψ_R] at hsub2
  rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hrp.1.trans hr.1
  have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
  have hψ_pos : 0 < ψ r := by
    rw [← hψ_0]; exact hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
  have hrr := hrr_inv r ⟨hr.1.le, hr.2.le⟩
  have hS1 : R_sym (ψ r) = r := by dsimp only [R_sym]; rw [abs_of_pos hψ_pos, hrr]
  have hS2 : R_sym (-(ψ r)) = r := by dsimp only [R_sym]; rw [abs_neg, abs_of_pos hψ_pos, hrr]
  have hρr_pos : 0 < rhoE n R r := by
    rw [rhoE_eq hrI]; exact hp0.trans (by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1)
  have hrt : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
    rw [rhoE_eq hrI]
    exact sqrt_pos.2 (by
      have := (by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1 : p < rho n r)
      nlinarith [hp0])
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
  have hpm : p ^ m = p ^ (m - 1) * p := by conv_lhs => rw [hm_eq, pow_succ]
  have hrm : r ^ m = r ^ (m - 1) * r := by conv_lhs => rw [hm_eq, pow_succ]
  simp only [Function.comp_apply, GT, hS1, hS2, hfψdef]
  set t1 := T (r • u_dir (ψ r)) (fun _ : Fin m => w_dir (ψ r))
  set t2 := T (r • u_dir (-(ψ r))) (fun _ : Fin m => w_dir (-(ψ r)))
  rw [hpm, hrm]
  field_simp [hr0.ne', hρr_pos.ne', hrt.ne']; ring

/-- Canonical minimizing Clairaut geodesic carrying BOTH:
1. Exact arbitrary-order `m ≥ 1` radial-gauge polar reduction for any continuous symmetric
   `m`-tensor `T` on an outer annulus `Metric.closedBall 0 R \ Metric.ball 0 r₀`, AND
2. Exact forward gauge kernel for the conformal symmetric covariant derivative
   `conformalSymCovDerivDiag k n n' v Dv` of any `C¹` symmetric `(k + 1)`-tensor potential `v`
   vanishing on `S²_R` (for EVERY `k : ℕ`, covering orders `m = k + 2 = 2, 3, 4, …`!). -/
theorem exists_minimizing_clairaut_symMTensor {n ρ' : ℝ → ℝ} {R p : ℝ} {u₁ u₂ : V}
    (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R)) (hρ'pos : ∀ r ∈ Icc 0 R, 0 < ρ' r)
    (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp : p ∈ Ioo 0 (rho n R)) (hπ : rayAngle n R p < π)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : inner ℝ u₁ u₂ = 0) :
    let r_p := turn n R p
    let Φ := rayAngle n R p / 2
    let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
    let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
    let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
    let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
    let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
    ∃ c : AdmissibleRadialCurve R (R • u_dir (-Φ)) (R • u_dir Φ),
      radialLen n c.γ c.γ' = radialBdryDist n R (R • u_dir (-Φ)) (R • u_dir Φ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, r_p ≤ ‖c.γ t‖) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, c.γ t ∈ Metric.ball (0 : V) R) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
        ∀ (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ),
          ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, IsSymMultilinear m (T x)) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
            IsRadialGaugeMultilinear m x (T x)) →
          symTensorXRayIntegral m n T c.γ c.γ' =
            p ^ m * ∫ r in Ioo r_p R,
              r ^ (m - 1) * (T (r • u_dir (ψ r)) (fun _ => w_dir (ψ r)) +
                T (r • u_dir (-(ψ r))) (fun _ => w_dir (-(ψ r)))) /
                (rhoE n R r ^ (2 * (m - 1)) * √(rhoE n R r ^ 2 - p ^ 2))) ∧
      (∀ (k : ℕ) (r₀ : ℝ), 0 < r₀ → r₀ < r_p →
        ∀ (v : V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ)
          (Dv : V → V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) ℝ),
          ContinuousOn v (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          ContinuousOn Dv (Metric.closedBall 0 R \ Metric.ball 0 r₀) →
          (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
            IsSymMultilinear (k + 1) (v x)) →
          (∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀, HasFDerivAt v (Dv x) x) →
          (∀ x ∈ Metric.sphere (0 : V) R, v x = 0) →
          ∫ t in (0 : ℝ)..1,
            conformalSymCovDerivDiag k n n' v Dv (c.γ t) (c.γ' t) /
              (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (k + 1) = 0) := by
  dsimp only
  obtain ⟨hm, -, -, -⟩ := rho_strictMono_and_linear_lower hR hρd hρ'c hρ'pos
  obtain ⟨hrp, hρrp, hAi, -, -, hApos⟩ :=
    smooth_herglotz_integrability hR hn hρd hρ'c hρ'pos hp
  set r_p := turn n R p
  set Φ := rayAngle n R p / 2 with hΦdef
  have hΦI : Φ ∈ Ioo 0 (π / 2) := ⟨by rw [hΦdef]; linarith, by rw [hΦdef]; linarith⟩
  have hp0 : 0 < p := hp.1
  have hcE := rhoE_continuous hR.le hn
  let u_dir : ℝ → V := fun a => Real.cos a • u₁ + Real.sin a • u₂
  let w_dir : ℝ → V := fun a => (-Real.sin a) • u₁ + Real.cos a • u₂
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm, hu₁₂]
  have hu_norm : ∀ a : ℝ, ‖u_dir a‖ = 1 := fun a => by
    have hsq : ‖u_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have hw_norm : ∀ a : ℝ, ‖w_dir a‖ = 1 := fun a => by
    have hsq : ‖w_dir a‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu₁, hu₂, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      linarith [Real.sin_sq_add_cos_sq a]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hsq)
  have huw_orth : ∀ a : ℝ, inner ℝ (u_dir a) (w_dir a) = 0 := fun a => by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
    simp only [conj_trivial]; ring
  set f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2)) with hfψdef
  set ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s with hψdef
  have hψ_0 : ψ r_p = 0 := intervalIntegral.integral_same
  have hψ_R : ψ R = Φ := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo, hΦdef,
      rayAngle, setIntegral_rhoE hR.le hp.1.le (fun r z => 1 / (r * √(z ^ 2 - p ^ 2)))]
    have hmul : (2 * p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        ∫ r in Ioo r_p R, p / (r * √(rhoE n R r ^ 2 - p ^ 2)) := by
      rw [show 2 * p * (∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2))) / 2 =
        p * ∫ r in Ioo r_p R, 1 / (r * √(rhoE n R r ^ 2 - p ^ 2)) by ring,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    exact hmul.symm
  have hfψ_cont : ContinuousOn f_ψ (Ioi r_p) := by
    refine continuousOn_const.div (continuousOn_id.mul
      (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun s hs => ?_
    have hs0 : 0 < s := hrp.1.trans hs
    have hρgt : p < rhoE n R s := by
      rcases le_or_gt s R with hle | hgt
      · rw [rhoE_eq ⟨hs0.le, hle⟩, ← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hs0.le, hle⟩ hs
      · rw [rhoE, min_eq_left hgt.le, max_eq_right hR.le]; exact hp.2
    exact (mul_pos hs0 (sqrt_pos.2 (by nlinarith [hp.1]))).ne'
  have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := r_p) (b := R)
      (f := f_ψ) (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
    rwa [uIcc_of_le hrp.2.le] at h1
  have hψ_deriv : ∀ r ∈ Ioc r_p R, HasDerivAt ψ (f_ψ r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2
        (hAi.mono_set (Ioc_subset_Ioc_right hr.2)))
      (hfψ_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
      (hfψ_cont.continuousAt (Ioi_mem_nhds hr.1))
  have hfψ_pos : ∀ r ∈ Ioc r_p R, 0 < f_ψ r := fun r hr => by
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2⟩
    have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
    have hsq : 0 < √(rhoE n R r ^ 2 - p ^ 2) := by
      rw [rhoE_eq hrI]; exact sqrt_pos.2 (by nlinarith [hp.1])
    simp only [hfψdef]; positivity
  have hψ_mono : StrictMonoOn ψ (Icc r_p R) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := f_ψ) (convex_Icc r_p R) hψ_cont
      (fun r hr => by rw [interior_Icc] at hr; exact (hψ_deriv r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (fun r hr => by rw [interior_Icc] at hr; exact hfψ_pos r ⟨hr.1, hr.2.le⟩)
  obtain ⟨r_rad, hr_mem, hrr_inv, hr_cont, hr_0, hr_Φ0, hr_deriv⟩ :=
    exists_clairaut_radial_inv hR hn hρd hρ'c hρ'pos hp hπ
  have hr_Φ : r_rad Φ = R := by rw [hΦdef]; exact hr_Φ0
  set g_rad : ℝ → ℝ := fun r => r * √(rhoE n R r ^ 2 - p ^ 2) / p with hgraddef
  have hgrad_cont : Continuous g_rad :=
    (continuous_id.mul (((hcE.pow 2).sub continuous_const).sqrt)).div_const p
  have hgrad_0 : g_rad r_p = 0 := by
    simp [hgraddef, rhoE_eq ⟨hrp.1.le, hrp.2.le⟩, hρrp]
  obtain ⟨hRsym'_cont, hRsym_deriv⟩ :=
    clairaut_sym_radius_deriv hΦI.1 hgrad_cont hr_cont hr_0 hgrad_0 hr_deriv
  set x : V := R • u_dir (-Φ)
  set y : V := R • u_dir Φ
  have hx : ‖x‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hy : ‖y‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
  have hang : angle x y = rayAngle n R p := by
    have hcos : inner ℝ x y = R ^ 2 * Real.cos (2 * Φ) := by
      dsimp only [x, y, u_dir]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁, hu₂, hu₁₂, hu₂₁]
      simp only [conj_trivial, Real.cos_neg, Real.sin_neg]
      have h1 : Real.cos Φ ^ 2 - Real.sin Φ ^ 2 = Real.cos (2 * Φ) := by
        linarith [Real.cos_two_mul Φ, Real.sin_sq_add_cos_sq Φ]
      rw [← h1]; ring
    have hca := cos_angle x y
    rw [hx, hy, hcos] at hca
    have hcos_eq : Real.cos (angle x y) = Real.cos (2 * Φ) := by rw [hca]; field_simp [hR.ne']
    have h1 := Real.injOn_cos ⟨angle_nonneg x y, angle_le_pi x y⟩
      ⟨by linarith [hΦI.1], by linarith [hΦI.2]⟩ hcos_eq
    linarith [hΦdef]
  set R_sym : ℝ → ℝ := fun a => r_rad |a|
  set R_sym' : ℝ → ℝ := fun a => if 0 ≤ a then g_rad (r_rad a) else -(g_rad (r_rad (-a)))
  have hRsym_mem : ∀ a ∈ Icc (-Φ) Φ, R_sym a ∈ Icc r_p R := fun a ha =>
    (hr_mem |a| ⟨abs_nonneg a, abs_le.2 ha⟩).1
  have hr_mem_oo : ∀ β ∈ Ioo 0 Φ, r_rad β ∈ Ioo r_p R := fun β hβ => by
    have hm1 := (hr_mem β ⟨hβ.1.le, hβ.2.le⟩)
    refine ⟨lt_of_le_of_ne hm1.1.1 fun heq => ?_, lt_of_le_of_ne hm1.1.2 fun heq => ?_⟩
    · have := hm1.2; rw [← heq] at this
      have h0 : (fun r => ∫ s in turn n R p..r,
          (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) s) (turn n R p) = 0 :=
        intervalIntegral.integral_same
      linarith [hβ.1]
    · have := hm1.2; rw [heq] at this
      have hR' : (fun r => ∫ s in turn n R p..r,
          (fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))) s) R = Φ := hψ_R
      linarith [hβ.2]
  have hr_deriv_at : ∀ β ∈ Ioo 0 Φ, HasDerivAt r_rad (g_rad (r_rad β)) β := fun β hβ =>
    (hr_deriv β ⟨hβ.1.le, hβ.2.le⟩).hasDerivAt (Icc_mem_nhds hβ.1 hβ.2)
  let α : ℝ → ℝ := fun t => (2 * t - 1) * Φ
  have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (-Φ) Φ := fun t ht =>
    ⟨by nlinarith [ht.1, hΦI.1], by nlinarith [ht.2, hΦI.1]⟩
  let tan_v : ℝ → V := fun a => R_sym' a • u_dir a + R_sym a • w_dir a
  let γ : ℝ → V := fun t => R_sym (α t) • u_dir (α t)
  let γ' : ℝ → V := fun t => (2 * Φ) • tan_v (α t)
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := by
    intro t ht
    have hα_d : HasDerivWithinAt α (2 * Φ) (Icc 0 1) t := by
      have h1 := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
      exact (by convert h1 using 1; ring : HasDerivAt α (2 * Φ) t).hasDerivWithinAt
    have hR_d : HasDerivWithinAt (fun s => R_sym (α s)) (R_sym' (α t) * (2 * Φ)) (Icc 0 1) t :=
      (hRsym_deriv (α t) (hα_mem t ht)).comp t hα_d hα_mem
    have hu_d : HasDerivAt u_dir (w_dir (α t)) (α t) :=
      ((Real.hasDerivAt_cos (α t)).smul_const u₁).add ((Real.hasDerivAt_sin (α t)).smul_const u₂)
    have hu_comp : HasDerivWithinAt (fun s => u_dir (α s)) ((2 * Φ) • w_dir (α t)) (Icc 0 1) t :=
      hu_d.scomp_hasDerivWithinAt t hα_d
    have hsm := hR_d.smul hu_comp
    convert hsm using 1
    dsimp only [γ', tan_v]; module
  have hRc : ContinuousOn R_sym (Icc (-Φ) Φ) :=
    hr_cont.comp continuous_abs.continuousOn fun a ha => ⟨abs_nonneg a, abs_le.2 ha⟩
  have huc : ContinuousOn u_dir (Icc (-Φ) Φ) :=
    (Real.continuous_cos.continuousOn.smul continuousOn_const).add
      (Real.continuous_sin.continuousOn.smul continuousOn_const)
  have hwc : ContinuousOn w_dir (Icc (-Φ) Φ) :=
    (Real.continuous_sin.continuousOn.neg.smul continuousOn_const).add
      (Real.continuous_cos.continuousOn.smul continuousOn_const)
  have hγ'_cont : ContinuousOn γ' (Icc 0 1) := by
    have hαc : ContinuousOn α (Icc 0 1) :=
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
    exact continuousOn_const.smul
      (((hRsym'_cont.comp hαc hα_mem).smul (huc.comp hαc hα_mem)).add
        ((hRc.comp hαc hα_mem).smul (hwc.comp hαc hα_mem)))
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = R_sym (α t) := fun t ht => by
    have hr0 : 0 < R_sym (α t) := hrp.1.trans_le (hRsym_mem (α t) (hα_mem t ht)).1
    dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
  let c : AdmissibleRadialCurve R x y := {
    γ := γ
    γ' := γ'
    hasDeriv := hγ_deriv
    cont_deriv := hγ'_cont
    in_ball := fun t ht => by rw [hγ_norm t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).2
    start_eq := by
      dsimp only [γ, x, R_sym, α]
      have h0 : (2 * (0 : ℝ) - 1) * Φ = -Φ := by ring
      rw [h0, abs_neg, abs_of_pos hΦI.1, hr_Φ]
    end_eq := by
      dsimp only [γ, y, R_sym, α]
      have h1 : (2 * (1 : ℝ) - 1) * Φ = Φ := by ring
      rw [h1, abs_of_pos hΦI.1, hr_Φ]
  }
  have htan_norm : ∀ a ∈ Icc (-Φ) Φ, ‖tan_v a‖ = R_sym a * rhoE n R (R_sym a) / p := by
    intro a ha
    have hr_m := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_m.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_m.2⟩
    have hρge : p ≤ rho n (R_sym a) := by
      rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hr_m.1
    have hρpos : 0 < rhoE n R (R_sym a) := by rw [rhoE_eq hrI]; exact hp0.trans_le hρge
    have hR'sq : R_sym' a ^ 2 = R_sym a ^ 2 * (rhoE n R (R_sym a) ^ 2 - p ^ 2) / p ^ 2 := by
      have hsq : 0 ≤ rhoE n R (R_sym a) ^ 2 - p ^ 2 := by rw [rhoE_eq hrI]; nlinarith
      dsimp only [R_sym] at hsq
      dsimp only [R_sym', R_sym, g_rad]
      by_cases h0 : 0 ≤ a
      · rw [ite_eq_left h0, abs_of_nonneg h0, div_pow, mul_pow,
          Real.sq_sqrt (by rwa [abs_of_nonneg h0] at hsq)]
      · rw [ite_eq_right h0, abs_of_neg (not_le.1 h0), neg_sq, div_pow, mul_pow,
          Real.sq_sqrt (by rwa [abs_of_neg (not_le.1 h0)] at hsq)]
    have hsq : ‖tan_v a‖ ^ 2 = (R_sym a * rhoE n R (R_sym a) / p) ^ 2 := by
      dsimp only [tan_v]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        hu_norm, hw_norm, huw_orth, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [conj_trivial, mul_one, mul_zero, add_zero, sq_abs]
      rw [hR'sq]; field_simp [hp0.ne']; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      n ‖c.γ t‖ * ‖c.γ' t‖ = (rhoE n R (R_sym (α t)) ^ 2 / p) * (2 * Φ) := by
    intro t ht
    have ha := hα_mem t ht
    have hr_m := hRsym_mem (α t) ha
    have hr0 : 0 < R_sym (α t) := hrp.1.trans_le hr_m.1
    have hrI : R_sym (α t) ∈ Icc 0 R := ⟨hr0.le, hr_m.2⟩
    have hn_eq : n (R_sym (α t)) = rhoE n R (R_sym (α t)) / R_sym (α t) := by
      rw [rhoE_eq hrI, rho]; field_simp [hr0.ne']
    rw [hγ_norm t ht]
    change n (R_sym (α t)) * ‖(2 * Φ) • tan_v (α t)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hΦI.1]), htan_norm (α t) ha, hn_eq]
    field_simp [hr0.ne', hp0.ne']
  have hρa_pos : ∀ a ∈ Icc (-Φ) Φ, 0 < rhoE n R (R_sym a) := fun a ha => by
    have hr_m := hRsym_mem a ha
    have hr0 : 0 < R_sym a := hrp.1.trans_le hr_m.1
    have hrI : R_sym a ∈ Icc 0 R := ⟨hr0.le, hr_m.2⟩
    rw [rhoE_eq hrI]
    exact hp0.trans_le (by rw [← hρrp]; exact hm.monotoneOn ⟨hrp.1.le, hrp.2.le⟩ hrI hr_m.1)
  have hlen : radialLen n c.γ c.γ' = rayTime n R p := by
    let gLen : ℝ → ℝ := fun a => rhoE n R (R_sym a) ^ 2 / p
    have hρE_Rc : ContinuousOn (fun a => rhoE n R (R_sym a)) (Icc (-Φ) Φ) :=
      hcE.comp_continuousOn hRc
    have hGL_c : ContinuousOn gLen (Icc (-Φ) Φ) :=
      ((continuous_pow 2).div_const p).comp_continuousOn hρE_Rc
    unfold radialLen
    have h1 : ∫ t in (0 : ℝ)..1, n ‖c.γ t‖ * ‖c.γ' t‖ =
        ∫ t in (0 : ℝ)..1, (gLen ∘ α) t * (2 * Φ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; exact hspeed t ht
    rw [h1]
    have hsub1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := α) (f' := fun _ => 2 * Φ) (g := gLen) (a := 0) (b := 1)
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul continuousOn_const)
      (fun t _ => by
        have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const Φ
        convert this using 1; ring)
      (fun _ _ => by linarith [hΦI.1])
    rw [hsub1, show α 0 = -Φ by simp [α], show α 1 = Φ by simp [α]; ring]
    have hiL := (hGL_c.mono (Icc_subset_Icc_right hΦI.1.le)).intervalIntegrable_of_Icc
      (μ := volume) (neg_nonpos.2 hΦI.1.le)
    have hiR := (hGL_c.mono (Icc_subset_Icc_left (neg_nonpos.2 hΦI.1.le))).intervalIntegrable_of_Icc
      (μ := volume) hΦI.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hflip : ∫ a in (-Φ)..0, gLen a = ∫ a in (0 : ℝ)..Φ, gLen a := by
      have h1' : ∫ a in (-Φ)..0, gLen a =
          -(∫ a in (-Φ)..0, (gLen ∘ fun a => -a) a * (-1)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun a _ => by
          dsimp only [Function.comp_apply, gLen, R_sym]; simp
      rw [h1']
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := fun a : ℝ => -a) (f' := fun _ => -1) (g := gLen)
        (a := -Φ) (b := 0) continuousOn_neg (fun z _ => hasDerivAt_neg z)
        (fun _ _ => by norm_num)
      rw [hsub, neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]
    rw [hflip, ← two_mul]
    have hsub2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := ψ) (f' := f_ψ) (g := gLen) (a := r_p) (b := R)
      (by rw [uIcc_of_le hrp.2.le]; exact hψ_cont)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact hψ_deriv r ⟨hr.1, hr.2.le⟩)
      (fun r hr => by rw [min_eq_left hrp.2.le, max_eq_right hrp.2.le] at hr
                      exact (hfψ_pos r ⟨hr.1, hr.2.le⟩).le)
    rw [hψ_0, hψ_R] at hsub2
    rw [← hsub2, intervalIntegral.integral_of_le hrp.2.le, integral_Ioc_eq_integral_Ioo]
    unfold rayTime
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hrp.1.trans hr.1
    have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
    have hψ_pos : 0 < ψ r := by
      rw [← hψ_0]; exact hψ_mono ⟨le_rfl, hrp.2.le⟩ ⟨hr.1.le, hr.2.le⟩ hr.1
    have hS : R_sym (ψ r) = r := by
      dsimp only [R_sym]; rw [abs_of_pos hψ_pos, hrr_inv r ⟨hr.1.le, hr.2.le⟩]
    simp only [Function.comp_apply, gLen, hS, hfψdef, rhoE_eq hrI]
    field_simp [hp0.ne', hr0.ne']
  have hmin : radialLen n c.γ c.γ' = radialBdryDist n R x y := by
    rw [hlen, radialBdryDist_eq_rayTime hR hn hρd hρ'c hρ'pos hanti hp hπ hx hy hang]
  refine ⟨c, hmin, fun t ht => by rw [hγ_norm t ht]; exact (hRsym_mem (α t) (hα_mem t ht)).1,
    fun t ht => ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hγ_norm t ⟨ht.1.le, ht.2.le⟩]
    have habs_lt : |α t| < Φ := by
      rw [abs_lt]; dsimp only [α]; constructor <;> nlinarith [ht.1, ht.2, hΦI.1]
    by_cases h0 : |α t| = 0
    · dsimp only [R_sym]; rw [h0, hr_0]; exact hrp.2
    · exact (hr_mem_oo |α t| ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0), habs_lt⟩).2
  · -- Pillar 1: Arbitrary-order `m ≥ 1` radial-gauge polar evaluation
    intro m hm1 r₀ _hr₀0 hr₀p T hT_cont _hT_sym hT_rad
    exact clairaut_symMTensor_polar_eval hR hn hm hp0 hrp hρrp hΦI hu₁ hu₂ hu₁₂ hfψdef hψ_0 hψ_R
      hψ_cont hψ_deriv hfψ_pos hψ_mono hr_cont hrr_inv hRsym_mem c rfl rfl hspeed hm1 hr₀p
      hT_cont hT_rad
  · -- Pillar 2: Arbitrary-order `m = k + 2` conformal symmetric covariant derivative gauge kernel!
    intro k r₀ _hr₀0 hr₀p v Dv hv_c hDv_c hv_sym hv_d hv_bdry
    exact clairaut_symMTensor_covderiv_gauge_zero hR hn hρd hρ'c hm hp0 hrp hρrp hΦI
      hu₁ hu₂ hu₁₂ hr_cont hr_Φ hRsym_mem hr_mem_oo hr_deriv_at hRsym'_cont hRsym_deriv
      hr₀p hv_c hDv_c hv_sym hv_d hv_bdry c rfl rfl htan_norm hspeed

/-! ## Section 3: Arbitrary-Order `m ≥ 1` Radial-Gauge X-Ray Injectivity (Outer-Shell & Global) -/

omit [CompleteSpace V] in
private lemma outerShell_symMTensor_radial_gauge_plane_eq_zero {m : ℕ} (hm1 : 1 ≤ m)
    {n : ℝ → ℝ} {R r₀ : ℝ} {e₁ e₂ : V}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : inner ℝ e₁ e₂ = 0)
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hpolar : ∀ p ∈ Ioo (rho n r₀) (rho n R), rayAngle n R p < π → ∀ φ₀ : ℝ,
      let r_p := turn n R p
      let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
      let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      ∫ r in Ioo r_p R,
        r ^ (m - 1) * (T (r • u_e (φ₀ + ψ r)) (fun _ => w_e (φ₀ + ψ r)) +
          T (r • u_e (φ₀ - ψ r)) (fun _ => w_e (φ₀ - ψ r))) /
          (rhoE n R r ^ (2 * (m - 1)) * √(rhoE n R r ^ 2 - p ^ 2)) = 0) :
    let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
    let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
    ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, T (r • u_e φ) (fun _ => w_e φ) = 0 := by
  dsimp only
  obtain ⟨ρ', hρd, hρ'c, hρ'pos, Lρ', hLρ'_nn, hρ'_lip⟩ := hH.exists_rho_deriv_lip
  have hm := hH.simple.strictMono hR
  have hn_c := hH.simple.cont
  set P := rho n R
  set ε := rho n r₀
  have hP0 : 0 < P := hH.simple.rho_R_pos hR
  have hε0 : 0 < ε := by
    have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0; rwa [rho_zero] at this
  have hεP : ε < P := hm ⟨hr₀0.le, hr₀R.le⟩ ⟨hR.le, le_rfl⟩ hr₀R
  obtain ⟨ρinv, Lq, hρinv_mem, hρinv_left, hρinv_mono, hρinv_cont, hLq_nn, hq_cont, hq_lip⟩ :=
    exists_rho_inv_q_lipschitz hR hn_c hρd hρ'c hρ'pos hLρ'_nn hρ'_lip
  let q : ℝ → ℝ := fun w => ρinv w * ρ' (ρinv w)
  let u_e : ℝ → V := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
  let w_e : ℝ → V := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
  let g_pol : ℝ → ℝ → ℝ := fun r φ => T (r • u_e φ) (fun _ : Fin m => w_e φ)
  have hu_norm : ∀ φ : ℝ, ‖u_e φ‖ = 1 := fun φ => (orthonormal_rot_frame he₁ he₂ he₁₂ φ).1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hg_cont : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 z.2) (Icc r₀ R ×ˢ univ) := by
    have hray : ContinuousOn (fun z : ℝ × ℝ => z.1 • u_e z.2) (Icc r₀ R ×ˢ univ) :=
      continuousOn_fst.smul
        (((Real.continuous_cos.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
          continuousOn_const).add
          ((Real.continuous_sin.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
            continuousOn_const))
    have hw_c : ContinuousOn (fun z : ℝ × ℝ => w_e z.2) (Icc r₀ R ×ˢ univ) :=
      (((Real.continuous_sin.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).neg.smul
        continuousOn_const).add
        ((Real.continuous_cos.continuousOn.comp continuousOn_snd (mapsTo_univ _ _)).smul
          continuousOn_const))
    have hmaps : MapsTo (fun z : ℝ × ℝ => z.1 • u_e z.2) (Icc r₀ R ×ˢ univ)
        (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun z hz => by
      have hnrm : ‖z.1 • u_e z.2‖ = z.1 := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0.le.trans hz.1.1), hu_norm, mul_one]
      exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnrm]; exact hz.1.2,
        by rw [Metric.mem_ball, dist_zero_right, hnrm, not_lt]; exact hz.1.1⟩
    exact (continuous_cmm_uncurry m).comp_continuousOn
      ((hT_cont.comp hray hmaps).prodMk (continuousOn_pi.2 fun _ => hw_c))
  have hg_per : ∀ r, Function.Periodic (g_pol r) (2 * π) := fun r φ => by
    simp only [g_pol, u_e, w_e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨Mg0, hMg0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg_cont.mono (Set.prod_mono Subset.rfl (subset_univ (Icc (0 : ℝ) (2 * π)))))
  let Mg : ℝ := max Mg0 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMg : ∀ r ∈ Icc r₀ R, ∀ φ : ℝ, |g_pol r φ| ≤ Mg := fun r hr φ => by
    let k0 : ℤ := ⌊φ / (2 * π)⌋
    let φ' := φ - (k0 : ℝ) * (2 * π)
    have hφ' : φ' ∈ Icc 0 (2 * π) := by
      have hf1 := Int.floor_le (φ / (2 * π))
      have hf2 := Int.lt_floor_add_one (φ / (2 * π))
      exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
        by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
    have hper : g_pol r φ = g_pol r φ' := by
      simp only [g_pol, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rw [hper]
    have h1 := hMg0 (r, φ') ⟨hr, hφ'⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hρinv_shell : ∀ u ∈ Icc ε P, ρinv u ∈ Icc r₀ R := fun u hu => by
    refine ⟨?_, (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1.2⟩
    have h0 : ρinv ε = r₀ := hρinv_left r₀ ⟨hr₀0.le, hr₀R.le⟩
    rw [← h0]; exact hρinv_mono.monotoneOn ⟨hε0.le, hεP.le⟩ ⟨hε0.le.trans hu.1, hu.2⟩ hu.1
  have hq_pos_ε : ∀ w ∈ Icc ε P, 0 < q w := fun w hw =>
    mul_pos (hr₀0.trans_le (hρinv_shell w hw).1)
      (hρ'pos _ (hρinv_mem w ⟨hε0.le.trans hw.1, hw.2⟩).1)
  have hn_pos_on : ∀ r ∈ Icc r₀ R, 0 < n r := fun r hr => by
    have hr0 : 0 < r := hr₀0.trans_le hr.1
    have hρpos : 0 < rho n r := by
      have := hm ⟨le_rfl, hR.le⟩ ⟨hr0.le, hr.2⟩ hr0; rwa [rho_zero] at this
    exact (mul_pos_iff_of_pos_left hr0).1 hρpos
  have hmode_zero : ∀ (k : ℕ) (isSin : Bool), ∀ r ∈ Icc r₀ R,
      ∫ φ in (0 : ℝ)..(2 * π),
        g_pol r φ * (if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)) = 0 := by
    intro k isSin
    let trig : ℝ → ℝ := fun φ => if isSin then Real.sin ((k : ℝ) * φ) else Real.cos ((k : ℝ) * φ)
    have htrig_c : Continuous trig := by
      unfold trig; split_ifs
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have htrig_bd : ∀ φ : ℝ, |trig φ| ≤ 1 := fun φ => by
      dsimp only [trig]; split_ifs
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    let mode : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..(2 * π), g_pol r φ * trig φ
    let scaledMode : ℝ → ℝ := fun r => mode r / (r ^ m * n r ^ (2 * m))
    let H : ℝ → ℝ := fun u => (n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) * scaledMode (ρinv u)
    have hmode_c : ContinuousOn mode (Icc r₀ R) := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have h1 : Continuous (fun z : Icc r₀ R × ℝ => g_pol z.1.1 z.2 * trig z.2) := by
        have hgc : Continuous (fun z : Icc r₀ R × ℝ => g_pol z.1.1 z.2) :=
          continuousOn_iff_continuous_domRestrict.1 hg_cont |>.comp
            (continuous_subtype_val.prodMap continuous_id |>.subtype_mk fun z => ⟨z.1.2, trivial⟩)
        exact hgc.mul (htrig_c.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * π)
    have hscaled_c : ContinuousOn scaledMode (Icc r₀ R) :=
      hmode_c.div ((continuousOn_id.pow m).mul ((hn_c.mono (Icc_subset_Icc_left hr₀0.le)).pow
        (2 * m))) fun r hr =>
        mul_ne_zero (pow_ne_zero m (hr₀0.trans_le hr.1).ne')
          (pow_ne_zero (2 * m) (hn_pos_on r hr).ne')
    have hH_cont : ContinuousOn H (Icc ε P) := by
      have hρinv_ε : ContinuousOn ρinv (Icc ε P) := hρinv_cont.mono (Icc_subset_Icc_left hε0.le)
      have h1 : ContinuousOn (fun u => n (ρinv u) ^ 2 * ρinv u / ρ' (ρinv u)) (Icc ε P) :=
        (((hn_c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).pow 2).mul
          hρinv_ε).div
          (hρ'c.comp hρinv_ε fun u hu => (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1)
          fun u hu => (hρ'pos _ (hρinv_mem u ⟨hε0.le.trans hu.1, hu.2⟩).1).ne'
      exact h1.mul (hscaled_c.comp hρinv_ε hρinv_shell)
    have hVolterra_open : ∀ p ∈ Ioo ε P,
        ∫ u in Ioo p P, (Real.cos ((k : ℝ) * psiKern q p u) / √(u ^ 2 - p ^ 2)) * H u = 0 := by
      intro p hp
      have hpI : p ∈ Ioo 0 P := ⟨hε0.trans hp.1, hp.2⟩
      have hπ_p : rayAngle n R p < π := ((hH.simple.exists_angle_inv hR).1 p hpI).2
      obtain ⟨hrp, hρrp, hAi, hTi, -, -⟩ :=
        smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hpI
      set r_p := turn n R p
      have hr₀_lt_rp : r₀ < r_p := by
        have h1 : rho n r₀ < rho n r_p := hρrp.symm ▸ hp.1
        exact (hm.lt_iff_lt ⟨hr₀0.le, hr₀R.le⟩ ⟨hrp.1.le, hrp.2.le⟩).1 h1
      let f_ψ : ℝ → ℝ := fun s => p / (s * √(rhoE n R s ^ 2 - p ^ 2))
      let ψ : ℝ → ℝ := fun r => ∫ s in r_p..r, f_ψ s
      let w : ℝ → ℝ := fun r =>
        r ^ (m - 1) / (rhoE n R r ^ (2 * (m - 1)) * √(rhoE n R r ^ 2 - p ^ 2))
      let K2 : ℝ → ℝ → ℝ := fun r φ₀ => (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) * w r * trig φ₀
      have hψ_cont : ContinuousOn ψ (Icc r_p R) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval
          (μ := volume) (a := r_p) (b := R) (f := f_ψ)
          (by rw [uIcc_of_le hrp.2.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hAi)
        rwa [uIcc_of_le hrp.2.le] at h1
      have hw_nn : ∀ r ∈ Ioo r_p R, 0 ≤ w r := fun r hr => by
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hρpos : 0 < rhoE n R r := by
          rw [rhoE_eq ⟨hr0.le, hr.2.le⟩]; exact hpI.1.trans (by
            rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ ⟨hr0.le, hr.2.le⟩ hr.1)
        dsimp only [w]; positivity
      have hw_int : IntegrableOn w (Ioo r_p R) volume := by
        have hbound_int : IntegrableOn
            (fun r => (R ^ m / (p ^ (2 * m))) *
              (2 * rhoE n R r ^ 2 / (r * √(rhoE n R r ^ 2 - p ^ 2)))) (Ioo r_p R) volume :=
          (hTi.mono_set Ioo_subset_Ioc_self).const_mul _
        refine hbound_int.mono' ?_ ?_
        · have hwc : ContinuousOn w (Ioo r_p R) := by
            have hcE := rhoE_continuous hR.le hn_c
            refine (continuousOn_id.pow (m - 1)).div
              (((hcE.continuousOn.pow (2 * (m - 1))).mul
                (((hcE.pow 2).sub continuous_const).sqrt.continuousOn))) fun r hr => ?_
            have hr0 : 0 < r := hrp.1.trans hr.1
            have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
            have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
            rw [rhoE_eq hrI]
            exact mul_ne_zero (pow_ne_zero _ (hpI.1.trans hρgt).ne')
              (sqrt_pos.2 (by nlinarith [hpI.1])).ne'
          exact hwc.aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr0 : 0 < r := hrp.1.trans hr.1
          have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
          have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
          have hρpos : 0 < rho n r := hpI.1.trans hρgt
          have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hpI.1])
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn r hr)]
          dsimp only [w]
          rw [rhoE_eq hrI]
          have hrm_le : r ^ m ≤ R ^ m := pow_le_pow_left₀ hr0.le hr.2.le m
          have hpm_le : p ^ (2 * m) ≤ rho n r ^ (2 * m) := pow_le_pow_left₀ hpI.1.le hρgt.le (2 * m)
          have hpow_r : r ^ m = r ^ (m - 1) * r := by
            conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
          have hpow_ρ : rho n r ^ (2 * m) = rho n r ^ (2 * (m - 1)) * rho n r ^ 2 := by
            rw [← pow_add]; congr 1; omega
          have hfrac : r ^ m / rho n r ^ (2 * m) ≤ R ^ m / p ^ (2 * m) :=
            div_le_div₀ (by positivity) hrm_le (pow_pos hpI.1 _) hpm_le
          have hstep1 : r ^ (m - 1) / (rho n r ^ (2 * (m - 1)) * √(rho n r ^ 2 - p ^ 2)) =
              (r ^ m / rho n r ^ (2 * m)) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) := by
            rw [hpow_r, hpow_ρ]; field_simp [hr0.ne', hρpos.ne', hrt.ne']
          rw [hstep1]
          have hfac_nn : 0 ≤ rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) := by positivity
          calc (r ^ m / rho n r ^ (2 * m)) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)))
              ≤ (R ^ m / p ^ (2 * m)) * (rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) :=
                mul_le_mul_of_nonneg_right hfrac hfac_nn
            _ ≤ (R ^ m / p ^ (2 * m)) * (2 * rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2))) := by
                have : rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) ≤
                    2 * rho n r ^ 2 / (r * √(rho n r ^ 2 - p ^ 2)) := by
                  rw [mul_div_assoc]; linarith
                exact mul_le_mul_of_nonneg_left this
                  (div_nonneg (pow_nonneg hR.le m) (pow_nonneg hpI.1.le (2 * m)))
      have hK_int : Integrable (Function.uncurry K2)
          ((volume.restrict (Ioo r_p R)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
        have hdom_r : Integrable (fun r => (2 * Mg) * w r) (volume.restrict (Ioo r_p R)) :=
          hw_int.const_mul (2 * Mg)
        have hdom_φ : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 (2 * π))) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hdom := hdom_r.mul_prod hdom_φ
        refine hdom.mono' ?_ ?_
        · have hψ_fst : ContinuousOn (fun z : ℝ × ℝ => ψ z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hψ_cont.comp continuousOn_fst fun z hz => Ioo_subset_Icc_self hz.1
          have hg_p : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 (z.2 + ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hg_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.add hψ_fst))
              fun z hz => ⟨⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩, trivial⟩
          have hg_m : ContinuousOn (fun z : ℝ × ℝ => g_pol z.1 (z.2 - ψ z.1))
              (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            hg_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.sub hψ_fst))
              fun z hz => ⟨⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩, trivial⟩
          have hcE := rhoE_continuous hR.le hn_c
          have hw_c : ContinuousOn (fun z : ℝ × ℝ => w z.1) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) := by
            have hw0 : ContinuousOn w (Ioo r_p R) :=
              (continuousOn_id.pow (m - 1)).div
                ((hcE.continuousOn.pow (2 * (m - 1))).mul
                  (((hcE.pow 2).sub continuous_const).sqrt.continuousOn)) fun r hr => by
                have hr0 : 0 < r := hrp.1.trans hr.1
                have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
                have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
                rw [rhoE_eq hrI]
                exact mul_ne_zero (pow_ne_zero _ (hpI.1.trans hρgt).ne')
                  (sqrt_pos.2 (by nlinarith [hpI.1])).ne'
            exact hw0.comp continuousOn_fst fun _ hz => hz.1
          have hKc : ContinuousOn (Function.uncurry K2) (Ioo r_p R ×ˢ Ioc 0 (2 * π)) :=
            ((hg_p.add hg_m).mul hw_c).mul (htrig_c.continuousOn.comp continuousOn_snd
              (mapsTo_univ _ _))
          rw [Measure.prod_restrict]
          exact hKc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)
        · rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)] with z hz
          rw [Real.norm_eq_abs]
          dsimp only [Function.uncurry, K2]
          have hsum : |g_pol z.1 (z.2 + ψ z.1) + g_pol z.1 (z.2 - ψ z.1)| ≤ 2 * Mg := by
            have h1 := hMg z.1 ⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩ (z.2 + ψ z.1)
            have h2 := hMg z.1 ⟨hr₀_lt_rp.le.trans hz.1.1.le, hz.1.2.le⟩ (z.2 - ψ z.1)
            exact (abs_add_le _ _).trans (by linarith)
          rw [abs_mul, abs_mul, abs_of_nonneg (hw_nn z.1 hz.1)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum (hw_nn z.1 hz.1)) (htrig_bd z.2)
            (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hMg_nn) (hw_nn z.1 hz.1))
      have hswap := MeasureTheory.integral_integral_swap hK_int
      have houter_zero : ∫ φ₀ in Ioc 0 (2 * π), (∫ r in Ioo r_p R, K2 r φ₀) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun φ₀ _ => ?_
        have h1 : ∫ r in Ioo r_p R, K2 r φ₀ =
            (∫ r in Ioo r_p R,
              r ^ (m - 1) * (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) /
                (rhoE n R r ^ (2 * (m - 1)) * √(rhoE n R r ^ 2 - p ^ 2))) * trig φ₀ := by
          rw [← MeasureTheory.integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by
            dsimp only [K2, w]; ring
        rw [h1, hpolar p hp hπ_p φ₀, zero_mul]
      have hinner_eval : ∀ r ∈ Ioo r_p R,
          ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
            2 * ((Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
              scaledMode r) := by
        intro r hr
        have hr0 : 0 < r := hrp.1.trans hr.1
        have hrI : r ∈ Icc 0 R := ⟨hr0.le, hr.2.le⟩
        have hcongr : ∫ φ₀ in Ioc 0 (2 * π), K2 r φ₀ =
            w r * ∫ φ₀ in (0 : ℝ)..(2 * π),
              (g_pol r (φ₀ + ψ r) + g_pol r (φ₀ - ψ r)) * trig φ₀ := by
          rw [intervalIntegral.integral_of_le h2pi.le, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun φ₀ _ => by dsimp only [K2]; ring
        rw [hcongr]
        have hgc_r : Continuous (fun φ => g_pol r φ) :=
          continuous_iff_continuousAt.2 fun φ =>
            (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ _ => ⟨⟨hr₀_lt_rp.le.trans hr.1.le, hr.2.le⟩, trivial⟩).continuousAt
              univ_mem
        have hcomb := plane_fourier_shift_combine hgc_r (hg_per r) k isSin (ψ r)
        rw [hcomb]
        have hn_pos := hn_pos_on r ⟨hr₀_lt_rp.le.trans hr.1.le, hr.2.le⟩
        have hρgt : p < rho n r := by rw [← hρrp]; exact hm ⟨hrp.1.le, hrp.2.le⟩ hrI hr.1
        have hrt : 0 < √(rho n r ^ 2 - p ^ 2) := sqrt_pos.2 (by nlinarith [hpI.1])
        dsimp only [scaledMode, mode, w, trig]
        rw [rhoE_eq hrI, rho, mul_pow]
        have hpow_r : r ^ m = r ^ (m - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
        have hpow_n : n r ^ (2 * m) = n r ^ (2 * (m - 1)) * n r ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hpow_r2 : r ^ (2 * (m - 1)) = r ^ (m - 1) * r ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_r, hpow_n, hpow_r2]
        field_simp [hr0.ne', hn_pos.ne', hrt.ne']
      have hrad_std : ∫ r in Ioo r_p R,
          (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
            scaledMode r = 0 := by
        have h2 : 2 * ∫ r in Ioo r_p R,
            (Real.cos ((k : ℝ) * ψ r) * (n r ^ 2 * r / √(rho n r ^ 2 - p ^ 2))) *
              scaledMode r = 0 := by
          rw [← MeasureTheory.integral_const_mul]
          refine Eq.trans ?_ (hswap.trans houter_zero)
          exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (hinner_eval r hr).symm
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      exact plane_mode_volterra_eq_zero hR hn_c hρd hρ'c hρ'pos hρinv_left hpI k hrad_std
    have hm_gt : ∀ r' ∈ Ioc r₀ R, mode r' = 0 := fun r' hr' => by
      have hr'0 : 0 < r' := hr₀0.trans hr'.1
      have hr'I : r' ∈ Icc 0 R := ⟨hr'0.le, hr'.2⟩
      set ε' := (ε + rho n r') / 2
      have hρr'_gt : ε < rho n r' := hm ⟨hr₀0.le, hr₀R.le⟩ hr'I hr'.1
      have hρr'_le : rho n r' ≤ P := hm.monotoneOn hr'I ⟨hR.le, le_rfl⟩ hr'.2
      have hε'_gt : ε < ε' := by dsimp only [ε']; linarith
      have hε'_0 : 0 < ε' := hε0.trans hε'_gt
      have hε'_lt_r' : ε' < rho n r' := by dsimp only [ε']; linarith
      have hε'_P : ε' < P := hε'_lt_r'.trans_le hρr'_le
      have hH0 := volterra_abel_cos_eq_zero k hε'_0 hε'_P hLq_nn
        (hq_cont.mono (Icc_subset_Icc_left hε'_0.le))
        (fun w hw => hq_pos_ε w ⟨hε'_gt.le.trans hw.1, hw.2⟩)
        (fun w₁ hw₁ w₂ hw₂ =>
          hq_lip w₁ ⟨hε'_0.le.trans hw₁.1, hw₁.2⟩ w₂ ⟨hε'_0.le.trans hw₂.1, hw₂.2⟩)
        (hH_cont.mono (Icc_subset_Icc_left hε'_gt.le))
        (fun p hp => hVolterra_open p ⟨hε'_gt.trans_le hp.1, hp.2⟩)
        (rho n r') ⟨hε'_lt_r'.le, hρr'_le⟩
      dsimp only [H, scaledMode] at hH0
      rw [hρinv_left r' hr'I] at hH0
      have hnr' : 0 < n r' := hn_pos_on r' ⟨hr'.1.le, hr'.2⟩
      have hfac1 : n r' ^ 2 * r' / ρ' r' ≠ 0 :=
        (div_pos (mul_pos (sq_pos_of_pos hnr') hr'0) (hρ'pos r' hr'I)).ne'
      have hdiv0 : mode r' / (r' ^ m * n r' ^ (2 * m)) = 0 :=
        (mul_eq_zero.1 hH0).resolve_left hfac1
      exact (div_eq_zero_iff.1 hdiv0).resolve_right
        (mul_ne_zero (pow_ne_zero m hr'0.ne') (pow_ne_zero (2 * m) hnr'.ne'))
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · have hlim : Tendsto mode (𝓝[>] r₀) (𝓝 (mode r₀)) :=
        ((hmode_c r₀ ⟨le_rfl, hr₀R.le⟩).mono_left
          (nhdsWithin_mono r₀ Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT hr₀R))
      have hzero_ev : mode =ᶠ[𝓝[>] r₀] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr₀R] with t ht
        exact hm_gt t ⟨ht.1, ht.2.le⟩
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero_ev.symm)
    · exact hm_gt r ⟨hgt, hr.2⟩
  intro r hr φ
  let k0 : ℤ := ⌊φ / (2 * π)⌋
  let φ' := φ - (k0 : ℝ) * (2 * π)
  have hφ' : φ' ∈ Icc 0 (2 * π) := by
    have hf1 := Int.floor_le (φ / (2 * π))
    have hf2 := Int.lt_floor_add_one (φ / (2 * π))
    exact ⟨by linarith only [(le_div_iff₀ h2pi).1 hf1],
      by linarith only [(div_lt_iff₀ h2pi).1 hf2]⟩
  have hper : g_pol r φ = g_pol r φ' := by
    simp only [g_pol, u_e, w_e, φ', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hg_c : ContinuousOn (g_pol r) (Icc 0 (2 * π)) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hr, trivial⟩
  change g_pol r φ = 0
  rw [hper]
  exact eq_zero_of_fourier_cos_sin_eq_zero hg_c
    (fun k => by simpa using hmode_zero k false r hr)
    (fun k => by simpa using hmode_zero k true r hr) φ' hφ'

/-- **Arbitrary-amplitude 3D curved-metric outer-shell arbitrary-order `m ≥ 1` radial-gauge
geodesic X-ray injectivity:** For ANY order `m ≥ 1`, any `0 < r₀ < R`, any `C²` simple Herglotz
radial index `n` on `[0, R]`, and any symmetric `m`-tensor `T` continuous ONLY on the outer shell
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (unrestricted inside `Metric.ball 0 r₀`!) in radial
gauge (`IsRadialGaugeMultilinear m x (T x)`), if `I_m T(c) = 0` along every minimizing `C¹` curve
`c` avoiding `Metric.closedBall 0 r₀`, then `T x = 0` everywhere on
`Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D {m : ℕ} (hm1 : 1 ≤ m)
    {n : ℝ → ℝ} {R r₀ : ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear m (T x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear m x (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        symTensorXRayIntegral m n T c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, T x = 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨ρ', hρd, hρ'c, hρ'pos⟩ := hH.simple.exists_rho_deriv
  have hm := hH.simple.strictMono hR
  have hn_c := hH.simple.cont
  have hanti := hH.simple.angle_strictAnti.antitoneOn
  intro x hx
  have hnx_ge : r₀ ≤ ‖x‖ := by
    have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
  have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  have hnx_pos : 0 < ‖x‖ := hr₀0.trans_le hnx_ge
  refine symMTensor_eq_zero_of_radial_gauge_and_tan_diag (norm_pos_iff.1 hnx_pos)
    (T x) (hT_sym x hx) (hT_rad x hx) fun w hxw => ?_
  by_cases hw0 : w = 0
  · subst hw0
    exact (T x).toMultilinearMap.map_coord_zero ⟨0, hm1⟩ rfl
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let e₁ : E3 := ‖x‖⁻¹ • x
  let e₂ : E3 := ‖w‖⁻¹ • w
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx_pos.le),
      inv_mul_cancel₀ hnx_pos.ne']
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnw_pos.le),
      inv_mul_cancel₀ hnw_pos.ne']
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp only [e₁, e₂]; rw [inner_smul_left, inner_smul_right, hxw, mul_zero, mul_zero]
  have hplane := outerShell_symMTensor_radial_gauge_plane_eq_zero hm1 hR hr₀0 hr₀R hH
    he₁ he₂ he₁₂ hT_cont (fun p hp hπ φ₀ => by
      have hpI : p ∈ Ioo 0 (rho n R) := ⟨(by
        have := hm ⟨le_rfl, hR.le⟩ ⟨hr₀0.le, hr₀R.le⟩ hr₀0
        rwa [rho_zero] at this : 0 < rho n r₀).trans hp.1, hp.2⟩
      obtain ⟨hrp, hρrp, -, -, -, -⟩ := smooth_herglotz_integrability hR hn_c hρd hρ'c hρ'pos hpI
      have hr₀rp : r₀ < turn n R p :=
        (hm.lt_iff_lt ⟨hr₀0.le, hr₀R.le⟩ ⟨hrp.1.le, hrp.2.le⟩).1 (hρrp.symm ▸ hp.1)
      let u₁ : E3 := Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂
      let u₂ : E3 := (-Real.sin φ₀) • e₁ + Real.cos φ₀ • e₂
      obtain ⟨hu₁, hu₂, hu₁₂⟩ := orthonormal_rot_frame he₁ he₂ he₁₂ φ₀
      obtain ⟨c, hmin, hge_rp, -, hrad_eval, -⟩ :=
        exists_minimizing_clairaut_symMTensor hR hn_c hρd hρ'c hρ'pos hanti hpI hπ hu₁ hu₂ hu₁₂
      have hsph : ∀ a : ℝ, R • (Real.cos a • u₁ + Real.sin a • u₂) ∈ Metric.sphere (0 : E3) R :=
        fun a => by
          have hun := (orthonormal_rot_frame hu₁ hu₂ hu₁₂ a).1
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hun,
            mul_one]
      have hI0 : symTensorXRayIntegral m n T c.γ c.γ' = 0 :=
        hxray _ (hsph _) _ (hsph _) c hmin fun t ht => hr₀rp.trans_le (hge_rp t ht)
      have heval := hrad_eval m hm1 r₀ hr₀0 hr₀rp T hT_cont hT_sym hT_rad
      rw [hI0] at heval
      have hint0 := (mul_eq_zero.1 heval.symm).resolve_left (pow_ne_zero m hpI.1.ne')
      have hu_rot : ∀ a : ℝ, Real.cos a • u₁ + Real.sin a • u₂ =
          Real.cos (φ₀ + a) • e₁ + Real.sin (φ₀ + a) • e₂ := fun a => by
        dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
      have hw_rot : ∀ a : ℝ, (-Real.sin a) • u₁ + Real.cos a • u₂ =
          (-Real.sin (φ₀ + a)) • e₁ + Real.cos (φ₀ + a) • e₂ := fun a => by
        dsimp only [u₁, u₂]; rw [Real.cos_add, Real.sin_add]; module
      refine Eq.trans ?_ hint0
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      have h1 := hu_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      have h2 := hu_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
      have h3 := hw_rot (∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2)))
      have h4 := hw_rot (-(∫ s in turn n R p..r, p / (s * √(rhoE n R s ^ 2 - p ^ 2))))
      rw [← sub_eq_add_neg] at h2 h4
      dsimp only
      rw [← h1, ← h2, ← h3, ← h4])
  have h0 := hplane ‖x‖ ⟨hnx_ge, hnx_le⟩ 0
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, zero_add, neg_zero] at h0
  have hx_eq : ‖x‖ • e₁ = x := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  have hw_eq : w = ‖w‖ • e₂ := by
    dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
  rw [hx_eq] at h0
  have hfun : (fun _ : Fin m => w) = fun _ : Fin m => ‖w‖ • e₂ := by funext _; exact hw_eq
  rw [hfun, ContinuousMultilinearMap.map_smul_univ, h0, smul_zero]

/-- **Global 3D curved-metric arbitrary-order `m ≥ 1` radial-gauge geodesic X-ray injectivity:**
Immediate 8-line corollary of the outer-shell theorem by taking `r₀ = ‖x‖ / 2`! -/
theorem curved_herglotz_symMTensor_radial_gauge_xray_injectivity_3D {m : ℕ} (hm1 : 1 ≤ m)
    {n : ℝ → ℝ} {R : ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ {0}))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsSymMultilinear m (T x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsRadialGaugeMultilinear m x (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        symTensorXRayIntegral m n T c.γ c.γ' = 0) :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, T x = 0 := by
  intro x hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
  set r₀ := ‖x‖ / 2
  have hr₀0 : 0 < r₀ := half_pos hnx_pos
  have hr₀R : r₀ < R := by dsimp only [r₀]; linarith
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ ⊆
      Metric.closedBall 0 R \ {0} := fun z hz =>
    ⟨hz.1, fun h0 => hz.2 (by rw [h0, Metric.mem_ball, dist_zero_right, norm_zero]; exact hr₀0)⟩
  have hx_shell : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ :=
    ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; dsimp only [r₀]; linarith⟩
  exact curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D hm1 hR hr₀0 hr₀R hH
    (hT_cont.mono hsub) (fun z hz => hT_sym z (hsub hz)) (fun z hz => hT_rad z (hsub hz))
    (fun a ha b hb c hmin _ => hxray a ha b hb c hmin) x hx_shell

/-! ## Section 4: Nonlinear Quartic-Finsler (`qP`-Hooke + Cubic Drift) Length & First Variation -/

omit [CompleteSpace V] in
/-- Nonlinear asymmetric curved-metric quartic-Finsler (`qP`-Hooke order-4 + cubic order-3)
arc-length functional
`L_ε(γ) = ∫₀¹ (√(n² ‖γ'‖² + 2 ε C(γ)(γ'⁴) / (n² ‖γ'‖²)) + ε T(γ)(γ'³) / (n ‖γ'‖)²) dt`. -/
def quarticFinslerLen (n : ℝ → ℝ)
    (C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    (ε : ℝ) (γ γ' : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (√(n ‖γ t‖ ^ 2 * ‖γ' t‖ ^ 2 +
        2 * ε * (C (γ t) (fun _ : Fin 4 => γ' t) / (n ‖γ t‖ ^ 2 * ‖γ' t‖ ^ 2))) +
      ε * (T (γ t) (fun _ : Fin 3 => γ' t) / (n ‖γ t‖ * ‖γ' t‖) ^ 2))

omit [CompleteSpace V] in
/-- Linearized order-4 + order-3 quartic-Finsler geodesic X-ray transform `I₄ C + I₃ T`. -/
def order34XRay (n : ℝ → ℝ)
    (C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    (γ γ' : ℝ → V) : ℝ :=
  symTensorXRayIntegral 4 n C γ γ' + symTensorXRayIntegral 3 n T γ γ'

omit [CompleteSpace V] in
/-- At `ε = 0`, `quarticFinslerLen` reduces identically to `radialLen n`. -/
theorem quarticFinslerLen_zero {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (c : AdmissibleRadialCurve R x y) :
    quarticFinslerLen n C T 0 c.γ c.γ' = radialLen n c.γ c.γ' := by
  dsimp only [quarticFinslerLen, radialLen]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hn0 : 0 ≤ n ‖c.γ t‖ := hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
  simp only [mul_zero, zero_mul, add_zero]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]

omit [CompleteSpace V] in
/-- Under orientation reversal, `I₄ C + I₃ T` splits into even (`I₄ C`) minus odd (`I₃ T`). -/
theorem order34XRay_reverse {n : ℝ → ℝ} {R : ℝ} {x y : V}
    (C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ)
    (c : AdmissibleRadialCurve R x y) :
    order34XRay n C T (reverseCurve c).γ (reverseCurve c).γ' =
      symTensorXRayIntegral 4 n C c.γ c.γ' - symTensorXRayIntegral 3 n T c.γ c.γ' := by
  dsimp only [order34XRay]
  rw [symTensorXRayIntegral_reverse, symTensorXRayIntegral_reverse]
  norm_num; ring

omit [CompleteSpace V] in
/-- **Unconditional exact first variation of the nonlinear curved-metric quartic-Finsler length:**
For ANY `C²` simple Herglotz radial index `n` on `[0, R]` and ANY admissible `C¹` curve `c` along
which `C ∘ c.γ` and `T ∘ c.γ` are continuous on `[0, 1]` (NO non-vanishing speed `c.γ' t ≠ 0` and
NO origin-avoidance hypothesis!), `ε ↦ quarticFinslerLen n C T ε c.γ c.γ'` has exact derivative
`order34XRay n C T c.γ c.γ' = I₄ C(c) + I₃ T(c)` at `ε = 0`. -/
theorem hasDerivAt_quarticFinslerLen_zero {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (c : AdmissibleRadialCurve R x y)
    (hCγ : ContinuousOn (fun t => C (c.γ t)) (Icc 0 1))
    (hTγ : ContinuousOn (fun t => T (c.γ t)) (Icc 0 1)) :
    HasDerivAt (fun ε : ℝ => quarticFinslerLen n C T ε c.γ c.γ')
      (order34XRay n C T c.γ c.γ') 0 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hn_c := hH.simple.cont
  obtain ⟨cn, hcn_pos, hcn_le⟩ := herglotz_index_lower_bound hR hH
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hnγ_ge : ∀ t ∈ Icc (0 : ℝ) 1, cn ≤ n ‖c.γ t‖ := fun t ht =>
    hcn_le ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
  have hnγ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < n ‖c.γ t‖ := fun t ht => hcn_pos.trans_le (hnγ_ge t ht)
  obtain ⟨MC0, hMC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hCγ
  obtain ⟨MT0, hMT0⟩ := isCompact_Icc.exists_bound_of_continuousOn hTγ
  let MC : ℝ := max MC0 0 + 1
  let MT : ℝ := max MT0 0 + 1
  have hMC_pos : 0 < MC := by dsimp only [MC]; linarith [le_max_right MC0 0]
  have hMT_pos : 0 < MT := by dsimp only [MT]; linarith [le_max_right MT0 0]
  have hC_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖C (c.γ t)‖ ≤ MC := fun t ht => by
    dsimp only [MC]; linarith [hMC0 t ht, le_max_left MC0 0, le_max_right MC0 0]
  have hT_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖T (c.γ t)‖ ≤ MT := fun t ht => by
    dsimp only [MT]; linarith [hMT0 t ht, le_max_left MT0 0, le_max_right MT0 0]
  classical
  let qC : ℝ → ℝ := fun t =>
    if c.γ' t = 0 then 0 else C (c.γ t) (fun _ : Fin 4 => ‖c.γ' t‖⁻¹ • c.γ' t) / n ‖c.γ t‖ ^ 4
  let qT : ℝ → ℝ := fun t => T (c.γ t) (fun _ : Fin 3 => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2
  have hqC_bd : ∀ t ∈ Icc (0 : ℝ) 1, |qC t| ≤ MC / cn ^ 4 := by
    intro t ht
    dsimp only [qC]
    by_cases hv : c.γ' t = 0
    · rw [ite_eq_left hv, abs_zero]; positivity
    · rw [ite_eq_right hv, abs_div, abs_of_pos (pow_pos (hnγ_pos t ht) 4)]
      have hunit : ‖‖c.γ' t‖⁻¹ • c.γ' t‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      have h1 : |C (c.γ t) (fun _ : Fin 4 => ‖c.γ' t‖⁻¹ • c.γ' t)| ≤ MC := by
        have hb := (C (c.γ t)).le_opNorm (fun _ : Fin 4 => ‖c.γ' t‖⁻¹ • c.γ' t)
        simp only [Real.norm_eq_abs, hunit, Finset.prod_const_one, mul_one] at hb
        exact hb.trans (hC_bd t ht)
      exact div_le_div₀ (by positivity) h1 (pow_pos hcn_pos 4)
        (pow_le_pow_left₀ hcn_pos.le (hnγ_ge t ht) 4)
  have hqT_bd : ∀ t ∈ Icc (0 : ℝ) 1, |qT t| ≤ (MT / cn ^ 2) * ‖c.γ' t‖ := by
    intro t ht
    dsimp only [qT]
    by_cases hv : c.γ' t = 0
    · simp [hv]
    · have hnv : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
      have h1 : |T (c.γ t) (fun _ : Fin 3 => c.γ' t)| ≤ MT * ‖c.γ' t‖ ^ 3 := by
        have hb := (T (c.γ t)).le_opNorm (fun _ : Fin 3 => c.γ' t)
        simp only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (hT_bd t ht) (pow_nonneg (norm_nonneg _) 3))
      rw [abs_div, abs_of_pos (pow_pos (mul_pos (hnγ_pos t ht) hnv) 2), mul_pow]
      calc |T (c.γ t) (fun _ : Fin 3 => c.γ' t)| / (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2)
          ≤ (MT * ‖c.γ' t‖ ^ 3) / (cn ^ 2 * ‖c.γ' t‖ ^ 2) :=
            div_le_div₀ (by positivity) h1 (by positivity)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcn_pos.le (hnγ_ge t ht) 2)
                (sq_nonneg _))
        _ = (MT / cn ^ 2) * ‖c.γ' t‖ := by field_simp [hcn_pos.ne', hnv.ne']
  -- Continuity of `qT` and `t ↦ n‖γ‖ ‖γ'‖ √(1 + 2ε qC)` & `t ↦ n‖γ‖ ‖γ'‖ qC` on `[0, 1]`!
  have hqT_cont : ContinuousOn qT (Icc 0 1) := by
    intro t ht
    by_cases hv : c.γ' t = 0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h0 : qT t = 0 := by simp [qT, hv]
      have hvc : ContinuousWithinAt c.γ' (Icc 0 1) t := c.cont_deriv t ht
      obtain ⟨δ, hδ, hsub⟩ :=
        Metric.continuousWithinAt_iff.1 hvc (ε / (MT / cn ^ 2)) (by positivity)
      refine ⟨δ, hδ, fun s hs hd => ?_⟩
      rw [Real.dist_eq, h0, sub_zero]
      have hvs : ‖c.γ' s‖ < ε / (MT / cn ^ 2) := by
        simpa [hv, dist_zero_right] using hsub hs hd
      have hle := hqT_bd s hs
      have hmul : (MT / cn ^ 2) * ‖c.γ' s‖ < ε := by
        have := mul_lt_mul_of_pos_left hvs (show 0 < MT / cn ^ 2 by positivity)
        rwa [mul_div_cancel₀ _ (show MT / cn ^ 2 ≠ 0 by positivity)] at this
      exact hle.trans_lt hmul
    · have hnum : ContinuousWithinAt (fun s => T (c.γ s) (fun _ : Fin 3 => c.γ' s)) (Icc 0 1) t :=
        ((continuous_cmm_uncurry 3).comp_continuousOn
          (hTγ.prodMk (continuousOn_pi.2 fun _ => c.cont_deriv))) t ht
      have hden : ContinuousWithinAt (fun s => (n ‖c.γ s‖ * ‖c.γ' s‖) ^ 2) (Icc 0 1) t :=
        ((hnγ_c.mul c.cont_deriv.norm).pow 2) t ht
      exact hnum.div hden (pow_ne_zero 2 (mul_ne_zero (hnγ_pos t ht).ne' (norm_ne_zero_iff.2 hv)))
  let Mq : ℝ := MC / cn ^ 4
  have hMq_pos : 0 < Mq := by positivity
  let δ : ℝ := 1 / (4 * Mq)
  have hδ_pos : 0 < δ := by positivity
  let F : ℝ → ℝ → ℝ := fun ε t => n ‖c.γ t‖ * ‖c.γ' t‖ * √(1 + 2 * ε * qC t) + ε * qT t
  let F' : ℝ → ℝ → ℝ := fun ε t =>
    n ‖c.γ t‖ * ‖c.γ' t‖ * (qC t / √(1 + 2 * ε * qC t)) + qT t
  have hrad_ge : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ 1 + 2 * ε * qC t := by
    intro ε hε t ht
    have hεa : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hmul : |2 * ε * qC t| ≤ 1 / 2 := by
      calc |2 * ε * qC t| = 2 * |ε| * |qC t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * δ * Mq := mul_le_mul (mul_le_mul_of_nonneg_left hεa.le zero_le_two)
            (hqC_bd t ht) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by dsimp only [δ]; field_simp [hMq_pos.ne']; ring
    linarith [(abs_le.1 hmul).1]
  have hL_eq : ∀ ε : ℝ, quarticFinslerLen n C T ε c.γ c.γ' = ∫ t in (0 : ℝ)..1, F ε t := by
    intro ε
    dsimp only [quarticFinslerLen, F, qT]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    congr 1
    by_cases hv : c.γ' t = 0
    · simp [hv, qC]
    · have hnv : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
      have hn0 : 0 < n ‖c.γ t‖ := hnγ_pos t ht
      have hC_hom : C (c.γ t) (fun _ : Fin 4 => c.γ' t) =
          ‖c.γ' t‖ ^ 4 * C (c.γ t) (fun _ : Fin 4 => ‖c.γ' t‖⁻¹ • c.γ' t) := by
        have hfun : (fun _ : Fin 4 => c.γ' t) =
            fun _ : Fin 4 => ‖c.γ' t‖ • (‖c.γ' t‖⁻¹ • c.γ' t) := by
          funext _; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
        conv_lhs => rw [hfun, ContinuousMultilinearMap.map_smul_univ]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hfac : n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2 +
          2 * ε * (C (c.γ t) (fun _ : Fin 4 => c.γ' t) / (n ‖c.γ t‖ ^ 2 * ‖c.γ' t‖ ^ 2)) =
          (n ‖c.γ t‖ * ‖c.γ' t‖) ^ 2 * (1 + 2 * ε * qC t) := by
        dsimp only [qC]; rw [ite_eq_right hv, hC_hom]; field_simp [hn0.ne', hnv.ne']
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hn0.le hnv.le)]
  -- Continuity of `F ε` and `F' 0` on `[0, 1]` for `|ε| < δ`
  have hqC_cont_at : ∀ t ∈ Icc (0 : ℝ) 1, c.γ' t ≠ 0 → ContinuousWithinAt qC (Icc 0 1) t := by
    intro t ht hv
    have hunit_c : ContinuousWithinAt (fun s => ‖c.γ' s‖⁻¹ • c.γ' s) (Icc 0 1) t :=
      ((c.cont_deriv.norm t ht).inv₀ (norm_ne_zero_iff.2 hv)).smul (c.cont_deriv t ht)
    have hnum_c : ContinuousWithinAt
        (fun s => C (c.γ s) (fun _ : Fin 4 => ‖c.γ' s‖⁻¹ • c.γ' s)) (Icc 0 1) t :=
      (continuous_cmm_uncurry 4).continuousAt.comp_continuousWithinAt
        ((hCγ t ht).prodMk (continuousWithinAt_pi.2 fun _ => hunit_c))
    have hquot_c : ContinuousWithinAt
        (fun s => C (c.γ s) (fun _ : Fin 4 => ‖c.γ' s‖⁻¹ • c.γ' s) / n ‖c.γ s‖ ^ 4) (Icc 0 1) t :=
      hnum_c.div ((hnγ_c.pow 4) t ht) (pow_ne_zero 4 (hnγ_pos t ht).ne')
    refine hquot_c.congr_of_eventuallyEq ?_ (by simp [qC, hv])
    have hne_ev : ∀ᶠ s in 𝓝[Icc 0 1] t, c.γ' s ≠ 0 :=
      (c.cont_deriv t ht).eventually_ne hv
    filter_upwards [hne_ev] with s hs
    simp [qC, hs]
  have hF_cont : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ContinuousOn (F ε) (Icc 0 1) := by
    intro ε hε
    refine ContinuousOn.add ?_ (continuousOn_const.mul hqT_cont)
    intro t ht
    by_cases hv : c.γ' t = 0
    · rw [Metric.continuousWithinAt_iff]
      intro η hη
      obtain ⟨Mn0, hMn0⟩ := isCompact_Icc.exists_bound_of_continuousOn hnγ_c
      let Mn : ℝ := max Mn0 0 + 1
      have hMn_pos : 0 < Mn := by dsimp only [Mn]; linarith [le_max_right Mn0 0]
      have hK_pos : 0 < Mn * √2 := by positivity
      obtain ⟨r, hr, hsub⟩ := Metric.continuousWithinAt_iff.1 (c.cont_deriv t ht)
        (η / (Mn * √2)) (by positivity)
      refine ⟨r, hr, fun s hs hd => ?_⟩
      have h0 : n ‖c.γ t‖ * ‖c.γ' t‖ * √(1 + 2 * ε * qC t) = 0 := by simp [hv]
      rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (hnγ_pos s hs).le
        (norm_nonneg _)) (sqrt_nonneg _))]
      have hrad_le : 1 + 2 * ε * qC s ≤ 2 := by
        have hεa : |ε| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
        have hmul : |2 * ε * qC s| ≤ 1 / 2 := by
          calc |2 * ε * qC s| = 2 * |ε| * |qC s| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
            _ ≤ 2 * δ * Mq := mul_le_mul (mul_le_mul_of_nonneg_left hεa.le zero_le_two)
                (hqC_bd s hs) (abs_nonneg _) (by positivity)
            _ = 1 / 2 := by dsimp only [δ]; field_simp [hMq_pos.ne']; ring
        linarith [(abs_le.1 hmul).2]
      have hns_le : n ‖c.γ s‖ ≤ Mn := by
        have h1 := hMn0 s hs; rw [Real.norm_eq_abs, abs_of_pos (hnγ_pos s hs)] at h1
        dsimp only [Mn]; linarith [le_max_left Mn0 0, le_max_right Mn0 0]
      have hvs : ‖c.γ' s‖ < η / (Mn * √2) := by simpa [hv, dist_zero_right] using hsub hs hd
      calc n ‖c.γ s‖ * ‖c.γ' s‖ * √(1 + 2 * ε * qC s)
          ≤ Mn * ‖c.γ' s‖ * √2 := mul_le_mul (mul_le_mul_of_nonneg_right hns_le (norm_nonneg _))
            (Real.sqrt_le_sqrt hrad_le) (sqrt_nonneg _) (by positivity)
        _ = (Mn * √2) * ‖c.γ' s‖ := by ring
        _ < (Mn * √2) * (η / (Mn * √2)) := mul_lt_mul_of_pos_left hvs hK_pos
        _ = η := mul_div_cancel₀ η hK_pos.ne'
    · exact ((hnγ_c t ht).mul (c.cont_deriv.norm t ht)).mul
        ((continuousWithinAt_const.add (continuousWithinAt_const.mul (hqC_cont_at t ht hv))).sqrt)
  have hF'0_cont : ContinuousOn (F' 0) (Icc 0 1) := by
    refine ContinuousOn.add ?_ hqT_cont
    intro t ht
    by_cases hv : c.γ' t = 0
    · rw [Metric.continuousWithinAt_iff]
      intro η hη
      obtain ⟨Mn0, hMn0⟩ := isCompact_Icc.exists_bound_of_continuousOn hnγ_c
      let Mn : ℝ := max Mn0 0 + 1
      have hMn_pos : 0 < Mn := by dsimp only [Mn]; linarith [le_max_right Mn0 0]
      have hK_pos : 0 < Mn * Mq := by positivity
      obtain ⟨r, hr, hsub⟩ := Metric.continuousWithinAt_iff.1 (c.cont_deriv t ht)
        (η / (Mn * Mq)) (by positivity)
      refine ⟨r, hr, fun s hs hd => ?_⟩
      have h0 : n ‖c.γ t‖ * ‖c.γ' t‖ * (qC t / √(1 + 2 * 0 * qC t)) = 0 := by simp [hv]
      rw [Real.dist_eq, h0, sub_zero]
      simp only [mul_zero, zero_mul, add_zero, Real.sqrt_one, div_one]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hnγ_pos s hs).le (norm_nonneg _))]
      have hns_le : n ‖c.γ s‖ ≤ Mn := by
        have h1 := hMn0 s hs; rw [Real.norm_eq_abs, abs_of_pos (hnγ_pos s hs)] at h1
        dsimp only [Mn]; linarith [le_max_left Mn0 0, le_max_right Mn0 0]
      have hvs : ‖c.γ' s‖ < η / (Mn * Mq) := by simpa [hv, dist_zero_right] using hsub hs hd
      calc n ‖c.γ s‖ * ‖c.γ' s‖ * |qC s|
          ≤ Mn * ‖c.γ' s‖ * Mq := mul_le_mul (mul_le_mul_of_nonneg_right hns_le (norm_nonneg _))
            (hqC_bd s hs) (abs_nonneg _) (by positivity)
        _ = (Mn * Mq) * ‖c.γ' s‖ := by ring
        _ < (Mn * Mq) * (η / (Mn * Mq)) := mul_lt_mul_of_pos_left hvs hK_pos
        _ = η := mul_div_cancel₀ η hK_pos.ne'
    · exact ((hnγ_c t ht).mul (c.cont_deriv.norm t ht)).mul
        ((hqC_cont_at t ht hv).div
          ((continuousWithinAt_const.add (continuousWithinAt_const.mul (hqC_cont_at t ht hv))).sqrt)
          (by norm_num))
  let bound : ℝ → ℝ := fun t => 2 * Mq * (n ‖c.γ t‖ * ‖c.γ' t‖) + |qT t|
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (uIoc 0 1)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun ε hε => ?_
    exact ((hF_cont ε hε).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hF0_int : IntervalIntegrable (F 0) volume 0 1 :=
    (hF_cont 0 (Metric.mem_ball_self hδ_pos)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 1)) :=
    (hF'0_cont.mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hbd_int : IntervalIntegrable bound volume 0 1 :=
    ((continuousOn_const.mul (hnγ_c.mul c.cont_deriv.norm)).add
      hqT_cont.abs).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hbd_le : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, ‖F' ε t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t ht ε hε => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hnn_t : 0 ≤ n ‖c.γ t‖ * ‖c.γ' t‖ := mul_nonneg (hnγ_pos t htI).le (norm_nonneg _)
    have hrt_ge : (1 / 2 : ℝ) ≤ √(1 + 2 * ε * qC t) := by
      calc (1 / 2 : ℝ) = √(1 / 4) := by norm_num
        _ ≤ √(1 + 2 * ε * qC t) := Real.sqrt_le_sqrt (by linarith [hrad_ge ε hε t htI])
    have hrt_pos : 0 < √(1 + 2 * ε * qC t) := by linarith
    have hquot : |qC t / √(1 + 2 * ε * qC t)| ≤ 2 * Mq := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      calc |qC t| ≤ Mq := hqC_bd t htI
        _ = 2 * Mq * (1 / 2) := by ring
        _ ≤ 2 * Mq * √(1 + 2 * ε * qC t) := mul_le_mul_of_nonneg_left hrt_ge (by positivity)
    rw [Real.norm_eq_abs]; dsimp only [F', bound]
    calc |n ‖c.γ t‖ * ‖c.γ' t‖ * (qC t / √(1 + 2 * ε * qC t)) + qT t|
        ≤ |n ‖c.γ t‖ * ‖c.γ' t‖ * (qC t / √(1 + 2 * ε * qC t))| + |qT t| := abs_add_le _ _
      _ = (n ‖c.γ t‖ * ‖c.γ' t‖) * |qC t / √(1 + 2 * ε * qC t)| + |qT t| := by
          rw [abs_mul, abs_of_nonneg hnn_t]
      _ ≤ (n ‖c.γ t‖ * ‖c.γ' t‖) * (2 * Mq) + |qT t| := by gcongr
      _ = 2 * Mq * (n ‖c.γ t‖ * ‖c.γ' t‖) + |qT t| := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun z => F z t) (F' ε t) ε := by
    refine Filter.Eventually.of_forall fun t ht ε hε => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hrad_pos : 0 < 1 + 2 * ε * qC t := by linarith [hrad_ge ε hε t (Ioc_subset_Icc_self ht)]
    have hlin : HasDerivAt (fun z : ℝ => 1 + 2 * z * qC t) (2 * qC t) ε := by
      have h1 : HasDerivAt (fun z : ℝ => (2 * qC t) * z) (2 * qC t) ε := by
        simpa using (hasDerivAt_id' ε).const_mul (2 * qC t)
      exact (h1.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => by ring)
    have hsq : HasDerivAt (fun z : ℝ => √(1 + 2 * z * qC t))
        (qC t / √(1 + 2 * ε * qC t)) ε := by
      have h1 := hlin.sqrt hrad_pos.ne'
      refine h1.congr_deriv ?_
      field_simp [(Real.sqrt_pos.2 hrad_pos).ne']
    have h2 : HasDerivAt (fun z : ℝ => z * qT t) (qT t) ε := by
      simpa using (hasDerivAt_id' ε).mul_const (qT t)
    exact (hsq.const_mul (n ‖c.γ t‖ * ‖c.γ' t‖)).add h2
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ_pos) hF_meas hF0_int hF'_meas hbd_le hbd_int hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' 0 t = order34XRay n C T c.γ c.γ' := by
    have hi2 : IntervalIntegrable qT volume 0 1 := hqT_cont.intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hi1 : IntervalIntegrable (fun t => n ‖c.γ t‖ * ‖c.γ' t‖ * qC t) volume 0 1 := by
      have hc1 : ContinuousOn (fun t => n ‖c.γ t‖ * ‖c.γ' t‖ * qC t) (Icc 0 1) :=
        (hF'0_cont.sub hqT_cont).congr fun t _ => by
          dsimp only [F']
          simp only [Pi.sub_apply, mul_zero, zero_mul, add_zero, Real.sqrt_one, div_one]
          ring
      exact hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hC_congr : ∫ t in (0 : ℝ)..1, n ‖c.γ t‖ * ‖c.γ' t‖ * qC t =
        symTensorXRayIntegral 4 n C c.γ c.γ' := by
      dsimp only [symTensorXRayIntegral]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      by_cases hv : c.γ' t = 0
      · simp [hv, qC]
      · have hnv : 0 < ‖c.γ' t‖ := norm_pos_iff.2 hv
        have hn0 : 0 < n ‖c.γ t‖ := hnγ_pos t ht
        have hC_hom : C (c.γ t) (fun _ : Fin 4 => c.γ' t) =
            ‖c.γ' t‖ ^ 4 * C (c.γ t) (fun _ : Fin 4 => ‖c.γ' t‖⁻¹ • c.γ' t) := by
          have hfun : (fun _ : Fin 4 => c.γ' t) =
              fun _ : Fin 4 => ‖c.γ' t‖ • (‖c.γ' t‖⁻¹ • c.γ' t) := by
            funext _; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
          conv_lhs => rw [hfun, ContinuousMultilinearMap.map_smul_univ]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        dsimp only [qC]
        rw [ite_eq_right hv, hC_hom]
        field_simp [hn0.ne', hnv.ne']; ring
    have hsplit : ∫ t in (0 : ℝ)..1, F' 0 t =
        (∫ t in (0 : ℝ)..1, n ‖c.γ t‖ * ‖c.γ' t‖ * qC t) + ∫ t in (0 : ℝ)..1, qT t := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ => by
        dsimp only [F']; simp only [mul_zero, zero_mul, add_zero, Real.sqrt_one, div_one]
    rw [hsplit, hC_congr]
    rfl
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hL_eq ε)

/-! ## Section 5: Mixed-Parity Order-3/4, Nonlinear Quartic-Finsler & Cloaking Theorems -/

/-- **Outer-shell 3D arbitrary-amplitude mixed-parity order-4 (`qP`-Hooke) + order-3 (cubic)
radial-gauge geodesic X-ray rigidity:** Vanishing `I₄ C + I₃ T = 0` on directed minimizing
outer-shell curves avoiding `Metric.closedBall 0 r₀` decouples via curve reversal (`I₄` even,
`I₃` odd) and forces `C = 0` AND `T = 0` on `Metric.closedBall 0 R \ Metric.ball 0 r₀`! -/
theorem curved_herglotz_outerShell_order34_xray_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {C : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hC_cont : ContinuousOn C (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hC_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 4 (C x))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 3 (T x))
    (hC_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 4 x (C x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 3 x (T x))
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        order34XRay n C T c.γ c.γ' = 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, C x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, T x = 0) := by
  have hdecouple : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        symTensorXRayIntegral 4 n C c.γ c.γ' = 0 ∧ symTensorXRayIntegral 3 n T c.γ c.γ' = 0 := by
    intro x hx y hy c hmin hAvoid
    have hfwd : symTensorXRayIntegral 4 n C c.γ c.γ' + symTensorXRayIntegral 3 n T c.γ c.γ' = 0 :=
      hxray x hx y hy c hmin hAvoid
    have hrev : symTensorXRayIntegral 4 n C c.γ c.γ' -
        symTensorXRayIntegral 3 n T c.γ c.γ' = 0 := by
      have h1 := hxray y hy x hx (reverseCurve c) (isMinimizing_reverse hmin)
        (reverseCurve_outerShell hAvoid)
      rwa [order34XRay_reverse] at h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D (by norm_num)
      hR hr₀0 hr₀R hH hC_cont hC_sym hC_rad
      (fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).1),
    curved_herglotz_outerShell_symMTensor_radial_gauge_xray_injectivity_3D (by norm_num)
      hR hr₀0 hr₀R hH hT_cont hT_sym hT_rad
      (fun x hx y hy c hmin hAvoid => (hdecouple x hx y hy c hmin hAvoid).2)⟩

/-- **Outer-shell 3D first-variation (linearised) quartic-Finsler (`qP`-Hooke + cubic drift)
rigidity, radial gauge:**
Stationarity of the nonlinear curved-metric quartic-Finsler length at `ε = 0` along all directed
minimizing outer-shell curves avoiding `Metric.closedBall 0 r₀` forces `C = 0` AND `T = 0` on
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (with `C, T` unrestricted inside `Metric.ball 0 r₀`!). -/
theorem curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D {n : ℝ → ℝ} {R r₀ : ℝ}
    {C : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hC_cont : ContinuousOn C (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hC_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 4 (C x))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 3 (T x))
    (hC_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 4 x (C x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 3 x (T x))
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => quarticFinslerLen n C T ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, C x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, T x = 0) := by
  refine curved_herglotz_outerShell_order34_xray_rigidity_3D hR hr₀0 hr₀R hH
    hC_cont hT_cont hC_sym hT_sym hC_rad hT_rad fun x hx y hy c hmin hAvoid => ?_
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  exact (hasDerivAt_quarticFinslerLen_zero hR hH c (hC_cont.comp hγ_c hγ_shell)
    (hT_cont.comp hγ_c hγ_shell)).unique (hstat x hx y hy c hmin hAvoid)

/-- **Global 3D first-variation (linearised) quartic-Finsler (`qP`-Hooke + cubic drift) rigidity,
radial gauge** on
`Metric.closedBall 0 R \ {0}` for arbitrary-amplitude simple Herglotz radial metrics. -/
theorem curved_herglotz_nonlinear_quarticFinsler_rigidity_3D {n : ℝ → ℝ} {R : ℝ}
    {C : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hC_cont : ContinuousOn C (Metric.closedBall 0 R \ {0}))
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ {0}))
    (hC_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsSymMultilinear 4 (C x))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsSymMultilinear 3 (T x))
    (hC_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsRadialGaugeMultilinear 4 x (C x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      IsRadialGaugeMultilinear 3 x (T x))
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        HasDerivAt (fun ε : ℝ => quarticFinslerLen n C T ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, C x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}, T x = 0) := by
  have hpoint : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      C x = 0 ∧ T x = 0 := by
    intro x hx
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hnx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    set r₀ := ‖x‖ / 2
    have hr₀0 : 0 < r₀ := half_pos hnx_pos
    have hr₀R : r₀ < R := by dsimp only [r₀]; linarith
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ ⊆
        Metric.closedBall 0 R \ {0} := fun z hz =>
      ⟨hz.1, fun h0 => hz.2 (by rw [h0, Metric.mem_ball, dist_zero_right, norm_zero]; exact hr₀0)⟩
    have hx_shell : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀ :=
      ⟨hx.1, by rw [Metric.mem_ball, dist_zero_right, not_lt]; dsimp only [r₀]; linarith⟩
    have hpair := curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D hR hr₀0 hr₀R hH
      (hC_cont.mono hsub) (hT_cont.mono hsub)
      (fun z hz => hC_sym z (hsub hz)) (fun z hz => hT_sym z (hsub hz))
      (fun z hz => hC_rad z (hsub hz)) (fun z hz => hT_rad z (hsub hz))
      (fun a ha b hb c hmin _ => hstat a ha b hb c hmin)
    exact ⟨hpair.1 x hx_shell, hpair.2 x hx_shell⟩
  exact ⟨fun x hx => (hpoint x hx).1, fun x hx => (hpoint x hx).2⟩

omit [CompleteSpace V] in
/-- **Exact interior-cloaking sharpness converse for quartic-Finsler tomography:** Any `(C, T)`
vanishing on `Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary inside
`Metric.ball 0 r₀`!) yields `I₄ C = 0`, `I₃ T = 0`, and `quarticFinslerLen n C T ε = radialLen n`
identically for EVERY `ε ∈ ℝ` along every outer-shell curve avoiding `Metric.closedBall 0 r₀`. -/
theorem outerShell_quarticFinsler_cloaking_converse {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {C : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ}
    {T : V → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    (hC_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, C z = 0)
    (hT_supp : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀, T z = 0)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    symTensorXRayIntegral 4 n C c.γ c.γ' = 0 ∧
      symTensorXRayIntegral 3 n T c.γ c.γ' = 0 ∧
      (∀ ε : ℝ, quarticFinslerLen n C T ε c.γ c.γ' = radialLen n c.γ c.γ') := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c.γ t ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    fun t ht => ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  refine ⟨?_, ?_, fun ε => ?_⟩
  · dsimp only [symTensorXRayIntegral]
    have hcongr : ∫ t in (0 : ℝ)..1,
        C (c.γ t) (fun _ : Fin 4 => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (4 - 1) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hC_supp (c.γ t) (hmem t ht), zero_apply, zero_div]
    rw [hcongr, intervalIntegral.integral_zero]
  · dsimp only [symTensorXRayIntegral]
    have hcongr : ∫ t in (0 : ℝ)..1,
        T (c.γ t) (fun _ : Fin 3 => c.γ' t) / (n ‖c.γ t‖ * ‖c.γ' t‖) ^ (3 - 1) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hT_supp (c.γ t) (hmem t ht), zero_apply, zero_div]
    rw [hcongr, intervalIntegral.integral_zero]
  · dsimp only [quarticFinslerLen, radialLen]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hn0 : 0 ≤ n ‖c.γ t‖ := hnn ‖c.γ t‖ ⟨norm_nonneg _, c.in_ball t ht⟩
    rw [hC_supp (c.γ t) (hmem t ht), hT_supp (c.γ t) (hmem t ht)]
    simp only [zero_apply, zero_div, mul_zero, add_zero]
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]

/-- Concrete strongly curved 3D outer-shell nonlinear quartic-Finsler (`qP`-Hooke + cubic drift)
rigidity witness on `Metric.closedBall 0 R \ Metric.ball 0 r₀ ⊂ ℝ³` for `n(r) = 1 + 10 r²`
(`quadIndex 1 10`, arbitrary amplitude). -/
theorem quadIndex_outerShell_nonlinear_quarticFinsler_rigidity_3D_example {R r₀ : ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    {C : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3)) ℝ}
    {T : EuclideanSpace ℝ (Fin 3) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) ℝ}
    (hC_cont : ContinuousOn C (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hT_cont : ContinuousOn T (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hC_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 4 (C x))
    (hT_sym : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsSymMultilinear 3 (T x))
    (hC_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 4 x (C x))
    (hT_rad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      IsRadialGaugeMultilinear 3 x (T x))
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        HasDerivAt (fun ε : ℝ => quarticFinslerLen (quadIndex 1 10) C T ε c.γ c.γ') 0 0) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, C x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀, T x = 0) :=
  curved_herglotz_outerShell_nonlinear_quarticFinsler_rigidity_3D hR hr₀0 hr₀R
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num))
    hC_cont hT_cont hC_sym hT_sym hC_rad hT_rad hstat

end MathlibExt.Analysis.Scattering.CurvedHerglotzOrder34TensorXRayRigidity3D
