/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.Nat
public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureStateExtension
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini

/-!
# Kadison–Singer Pure-State Projection & Spectral-Gap Resolvent Paving for Almost Mathieu

Bridge 2, Rung 1 uniting **Pillar #3 (Kadison–Singer unique pure-state extension & Anderson
paving)** with **Pillar #6A (Unconditional Ten Martini, critical measure-zero Cantor spectrum,
Combes–Thomas exponential resolvent decay, and Kotani diagonal Green's function)**:

1. **Countable `ℓ²` Unitary Reindexing & Kadison–Singer Transfer (`lpCongrLeft`, `opEquiv`,
   `paving_selfAdjoint_zeroDiag_scaled`):**
   - For any bijection `e : ι ≃ ℕ`, builds the canonical unitary equivalence
     `lpCongrLeft e : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] Ell2` and the `C*`-algebra isomorphism
     `opEquiv e : (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) ≃⋆ₐ[ℂ] Op`, preserving operator norms, adjoints,
     spectra, resolvents, and matching diagonal entries identically:
     `diagEntry (opEquiv e T) k = T (lp.single 2 (e.symm k) 1) (e.symm k)`.
   - Scales `paving_ell2` uniformly in `‖H‖` with a universal coloring count `r(ε)` depending
     only on `ε > 0`.
2. **Ultrafilter Pure Diagonal States & Canonical Unique Extensions (`ultrafilterDiagState`,
   `isPureDiagonalState_ultrafilterDiagState`, `ultrafilterPureState`):**
   - For every ultrafilter `𝒰 : Ultrafilter ℕ` (principal or free at infinity), proves that the
     ultrafilter diagonal limit `T ↦ lim_𝒰 ⟪e_k, T e_k⟫` is a **pure diagonal state** on the
     atomic masa `ℓ^∞` of `B(ℓ²(ℕ))` via pre-GNS Cauchy–Schwarz, and identifies its unique
     Kadison–Singer state extension `ultrafilterPureState 𝒰` on all of `B(ℓ²(ℕ))`.
3. **Exact Kinetic Annihilation, Shift-Covariant Diagonal Green's Function & Uniform Herglotz
   Bound for Almost Mathieu (`pureState_almostMathieu_kinetic_annihilation`,
   `resolvent_unitSiteVec_diag_eq_neg_greenDiag`, `greenDiag_im_ge_uniform`,
   `ultrafilterPureState_almostMathieu_resolvent`):**
   - Every pure diagonal state extension kills the 1D bilateral discrete Laplacian identically and
     projects `H_{α, λ, θ}` onto its diagonal potential `2 λ cos(2π(θ + nα))`.
   - Proves exact shift covariance of the diagonal Green's function
     `⟪δ_n, R(z) δ_n⟫ = -greenDiag α λ (θ + n α) z` for all `n : ℤ`, the uniform phase-free
     Herglotz lower bound `Im G_{0,0}(z, x) ≥ Im z / (‖z‖ + 2 + 2 |λ|)² > 0` for `Im z > 0`, and
     exact ultrafilter pure-state evaluation `ψ_𝒰(Φ(R(z))) = lim_𝒰 (-G_{0,0}(z, θ + e⁻¹(k) α))`.
4. **Dense (and Critically Full-Measure) Spectral-Gap Resolvent Paving & Combes–Thomas Bridge
   (`dense_realResolventSet_almostMathieu`, `ae_mem_realResolventSet_critical`,
   `almostMathieu_gap_resolvent_paving_and_combesThomas`,
   `kadisonSinger_almostMathieu_spectral_bridge_capstone`,
   `kadisonSinger_critical_almostMathieu_fullMeasure_paving`):**
   - From unconditional Ten Martini (`ten_martini_unconditional`), proves that the real spectral
     gap set `realResolventSet α λ θ = {E : ℝ | (E : ℂ) ∈ ρ(H_{α, λ, θ})}` is **open and dense**
     in `ℝ` for every irrational `α` and `λ ≠ 0`, and has **full Lebesgue measure** at critical
     coupling `|λ| = 1` (`volume_real_spectrum_critical_abs_one_eq_zero`).
   - At every gap energy `E` in this dense (and critically full-measure) set, simultaneously
     certifies: (i) universal `r(ε)` Kadison–Singer paving of the infinite-bandwidth off-diagonal
     resolvent `Φ(R(E)) - E(Φ(R(E)))`, (ii) explicit Combes–Thomas exponential off-diagonal decay
     at rate `η = log(1 + dist(E, σ(H)) / 4) > 0`, and (iii) exact Kadison–Singer pure-state
     diagonal Green's function projection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu

open Complex Filter MeasureTheory Topology Set
open scoped ComplexOrder ENNReal _root_.lp _root_.InnerProduct _root_.InnerProductSpace
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini

/-! ### Section 1: Countable `ℓ²` Unitary Reindexing & Kadison–Singer Transfer -/

section CountableTransfer

/-- Reindexing a vector in `ℓ²(ι, ℂ)` along a bijection `e : ι ≃ ℕ` preserves `Memℓp · 2`. -/
theorem memℓp_comp_equiv {ι : Type*} (e : ι ≃ ℕ) (u : ℓ²(ι, ℂ)) :
    Memℓp (fun n : ℕ => u (e.symm n)) 2 := by
  apply memℓp_gen
  have h := (lp.memℓp u).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have heq : (fun n : ℕ => ‖u (e.symm n)‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun x : ι => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑e.symm := rfl
  rw [heq]
  exact (Equiv.summable_iff e.symm).mpr h

/-- Inverse reindexing from `Ell2 = ℓ²(ℕ, ℂ)` to `ℓ²(ι, ℂ)` preserves `Memℓp · 2`. -/
theorem memℓp_comp_equiv_symm {ι : Type*} (e : ι ≃ ℕ) (v : Ell2) :
    Memℓp (fun x : ι => v (e x)) 2 := by
  apply memℓp_gen
  have h := (lp.memℓp v).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have heq : (fun x : ι => ‖v (e x)‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun n : ℕ => ‖v n‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑e := rfl
  rw [heq]
  exact (Equiv.summable_iff e).mpr h

/-- Canonical unitary equivalence `ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` induced by a bijection `e : ι ≃ ℕ`. -/
def lpCongrLeft {ι : Type*} (e : ι ≃ ℕ) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] Ell2 where
  toFun u := ⟨fun n => u (e.symm n), memℓp_comp_equiv e u⟩
  map_add' u v := by ext n; rfl
  map_smul' c u := by ext n; rfl
  invFun v := ⟨fun x => v (e x), memℓp_comp_equiv_symm e v⟩
  left_inv u := by ext x; simp
  right_inv v := by ext n; simp
  norm_map' u := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    let v : Ell2 := ⟨fun n => u (e.symm n), memℓp_comp_equiv e u⟩
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum hpos v
      have h2' := lp.norm_rpow_eq_tsum hpos u
      simp only [h2, Real.rpow_two] at h1 h2'
      rw [h1, h2']
      exact e.symm.tsum_eq fun x => ‖u x‖ ^ 2
    change ‖v‖ = ‖u‖
    nlinarith [norm_nonneg v, norm_nonneg u]

@[simp] theorem lpCongrLeft_apply {ι : Type*} (e : ι ≃ ℕ) (u : ℓ²(ι, ℂ)) (n : ℕ) :
    lpCongrLeft e u n = u (e.symm n) := rfl

@[simp] theorem lpCongrLeft_symm_apply {ι : Type*} (e : ι ≃ ℕ) (v : Ell2) (x : ι) :
    (lpCongrLeft e).symm v x = v (e x) := rfl

theorem lpCongrLeft_single {ι : Type*} [DecidableEq ι] (e : ι ≃ ℕ) (x : ι) :
    lpCongrLeft e (lp.single (E := fun _ : ι => ℂ) 2 x (1 : ℂ)) = basisVec (e x) := by
  ext n
  rw [lpCongrLeft_apply, lp.single_apply, basisVec_apply, Pi.single_apply]
  by_cases h : e.symm n = x
  · have h' : n = e x := by rw [← h, e.apply_symm_apply]
    simp [h']
  · have h' : n ≠ e x := fun hn => h (by rw [hn, e.symm_apply_apply])
    simp [h, h']

theorem lpCongrLeft_symm_basisVec {ι : Type*} [DecidableEq ι] (e : ι ≃ ℕ) (k : ℕ) :
    (lpCongrLeft e).symm (basisVec k) =
      lp.single (E := fun _ : ι => ℂ) 2 (e.symm k) (1 : ℂ) := by
  apply (lpCongrLeft e).injective
  rw [(lpCongrLeft e).apply_symm_apply, lpCongrLeft_single, e.apply_symm_apply]

/-- Canonical `C*`-algebra isomorphism `B(ℓ²(ι, ℂ)) ≃⋆ₐ[ℂ] B(ℓ²(ℕ, ℂ))` conjugating by
`lpCongrLeft e`. -/
def opEquiv {ι : Type*} (e : ι ≃ ℕ) : (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) ≃⋆ₐ[ℂ] Op :=
  (lpCongrLeft e).conjStarAlgEquiv

theorem opEquiv_apply_apply {ι : Type*} (e : ι ≃ ℕ) (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) (v : Ell2) :
    opEquiv e T v = lpCongrLeft e (T ((lpCongrLeft e).symm v)) := rfl

theorem norm_opEquiv {ι : Type*} (e : ι ≃ ℕ) (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    ‖opEquiv e T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    rw [opEquiv_apply_apply, (lpCongrLeft e).norm_map]
    calc ‖T ((lpCongrLeft e).symm v)‖
        ≤ ‖T‖ * ‖(lpCongrLeft e).symm v‖ := T.le_opNorm _
      _ = ‖T‖ * ‖v‖ := by rw [(lpCongrLeft e).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (opEquiv e T)) fun u => ?_
    have h1 : ‖T u‖ = ‖opEquiv e T (lpCongrLeft e u)‖ := by
      rw [opEquiv_apply_apply, (lpCongrLeft e).symm_apply_apply, (lpCongrLeft e).norm_map]
    rw [h1]
    calc ‖opEquiv e T (lpCongrLeft e u)‖
        ≤ ‖opEquiv e T‖ * ‖lpCongrLeft e u‖ := (opEquiv e T).le_opNorm _
      _ = ‖opEquiv e T‖ * ‖u‖ := by rw [(lpCongrLeft e).norm_map]

theorem isSelfAdjoint_opEquiv {ι : Type*} (e : ι ≃ ℕ) {T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)}
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (opEquiv e T) := by
  rw [IsSelfAdjoint, ← map_star, hT.star_eq]

theorem diagEntry_opEquiv {ι : Type*} [DecidableEq ι] (e : ι ≃ ℕ)
    (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) (k : ℕ) :
    diagEntry (opEquiv e T) k =
      T (lp.single (E := fun _ : ι => ℂ) 2 (e.symm k) (1 : ℂ)) (e.symm k) := by
  rw [diagEntry, opEquiv_apply_apply, lpCongrLeft_symm_basisVec, lpCongrLeft_apply]

theorem isDiagonal_opEquiv_iff {ι : Type*} [DecidableEq ι] (e : ι ≃ ℕ)
    (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    IsDiagonal (opEquiv e T) ↔
      ∀ x y : ι, x ≠ y → T (lp.single (E := fun _ : ι => ℂ) 2 y (1 : ℂ)) x = 0 := by
  constructor
  · intro hD x y hxy
    have hne : e x ≠ e y := fun h => hxy (e.injective h)
    have h := hD (e x) (e y) hne
    rw [inner_basisVec_left, opEquiv_apply_apply, lpCongrLeft_symm_basisVec,
      lpCongrLeft_apply, e.symm_apply_apply, e.symm_apply_apply] at h
    exact h
  · intro hT i j hij
    rw [inner_basisVec_left, opEquiv_apply_apply, lpCongrLeft_symm_basisVec, lpCongrLeft_apply]
    exact hT (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))

theorem spectrum_opEquiv {ι : Type*} (e : ι ≃ ℕ) (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    spectrum ℂ (opEquiv e T) = spectrum ℂ T :=
  AlgEquiv.spectrum_eq (opEquiv e).toAlgEquiv T

theorem opEquiv_resolvent {ι : Type*} (e : ι ≃ ℕ) (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) (z : ℂ) :
    opEquiv e (resolvent T z) = resolvent (opEquiv e T) z := by
  unfold resolvent
  set a := algebraMap ℂ (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) z - T
  have hmap : opEquiv e a = algebraMap ℂ Op z - opEquiv e T := by
    dsimp only [a]
    rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  rw [← hmap]
  by_cases ha : IsUnit a
  · let u := ha.unit
    let u' : Units Op :=
      ⟨opEquiv e a, opEquiv e (↑u⁻¹),
        by rw [← map_mul, show a * ↑u⁻¹ = 1 from ha.mul_val_inv, map_one],
        by rw [← map_mul, show ↑u⁻¹ * a = 1 from ha.val_inv_mul, map_one]⟩
    have h1 : Ring.inverse a = ↑u⁻¹ := Ring.inverse_unit u
    have h2 : Ring.inverse (opEquiv e a) = opEquiv e (↑u⁻¹) := Ring.inverse_unit u'
    rw [h1, h2]
  · have hnot : ¬ IsUnit (opEquiv e a) := by
      intro h
      apply ha
      obtain ⟨v, hv⟩ := h
      refine ⟨⟨(opEquiv e).symm v, (opEquiv e).symm (↑v⁻¹),
        by rw [← map_mul, v.mul_inv, map_one],
        by rw [← map_mul, v.inv_mul, map_one]⟩, ?_⟩
      change (opEquiv e).symm v = a
      rw [hv, (opEquiv e).symm_apply_apply]
    rw [Ring.inverse_non_unit a ha, Ring.inverse_non_unit (opEquiv e a) hnot, map_zero]

/-- `diagExpect` preserves self-adjointness. -/
theorem isSelfAdjoint_diagExpect {T : Op} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (diagExpect T) := by
  rw [IsSelfAdjoint]
  refine ext_basisVec fun j => ?_
  rw [(isDiagonal_diagExpect T).star_apply_basisVec, diagExpect_basisVec]
  congr 1
  rw [diagEntry_diagExpect, ← diagEntry_star, hT.star_eq]

/-- The diagonal expectation `diagExpect` is a contraction on `B(ℓ²(ℕ))`. -/
theorem norm_diagExpect_le (T : Op) : ‖diagExpect T‖ ≤ ‖T‖ := by
  refine (norm_diagOp_le _).trans ?_
  exact lp.norm_le_of_forall_le (norm_nonneg T) (norm_diagEntry_le T)

/-- **Universal scaled Kadison–Singer / Anderson paving on `B(ℓ²(ℕ))`:** for every `ε > 0`, there
exists a universal number of colors `r > 0` (independent of operator norm) such that EVERY
self-adjoint zero-diagonal operator `H : Op` admits an `r`-coloring `col : ℕ → Fin r` satisfying
`‖P_j H P_j‖ ≤ ε ‖H‖` for all `j : Fin r`. -/
theorem paving_selfAdjoint_zeroDiag_scaled (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ H : Op, IsSelfAdjoint H → (∀ i, diagEntry H i = 0) →
      ∃ col : ℕ → Fin r, ∀ j,
        ‖diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})‖ ≤ ε * ‖H‖ := by
  obtain ⟨r, hr, hpave⟩ := paving_ell2 ε hε
  refine ⟨r, hr, fun H hH hdiag => ?_⟩
  by_cases hH0 : ‖H‖ = 0
  · have hHz : H = 0 := norm_eq_zero.mp hH0
    refine ⟨fun _ => ⟨0, hr⟩, fun j => ?_⟩
    simp [hHz]
  · have hHpos : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg H) (Ne.symm hH0)
    let a : ℂ := ((‖H‖⁻¹ : ℝ) : ℂ)
    have hsa : IsSelfAdjoint (a • H) := by
      rw [IsSelfAdjoint, star_smul, hH.star_eq, Complex.star_def, Complex.conj_ofReal]
    have hdiag' : ∀ i, diagEntry (a • H) i = 0 := fun i => by
      rw [diagEntry_smul, hdiag, mul_zero]
    have hnorm : ‖a • H‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hHpos),
        inv_mul_cancel₀ hHpos.ne']
    obtain ⟨col, hcol⟩ := hpave (a • H) hsa hdiag' hnorm
    refine ⟨col, fun j => ?_⟩
    have hj := hcol j
    have hpull : diagProj (col ⁻¹' {j}) * (a • H) * diagProj (col ⁻¹' {j}) =
        a • (diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hpull, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hHpos)] at hj
    have hmul := mul_le_mul_of_nonneg_right hj hHpos.le
    have hcancel : ‖H‖⁻¹ * ‖diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})‖ * ‖H‖ =
        ‖diagProj (col ⁻¹' {j}) * H * diagProj (col ⁻¹' {j})‖ := by
      field_simp [hHpos.ne']
    linarith

end CountableTransfer

/-! ### Section 2: Ultrafilter Pure Diagonal States & Canonical Unique Extensions -/

section UltrafilterPureStates

/-- The ultrafilter diagonal functional `T ↦ lim_𝒰 ⟪e_k, T e_k⟫` on `B(ℓ²(ℕ))`. -/
def ultrafilterDiagState (𝒰 : Ultrafilter ℕ) (T : Op) : ℂ :=
  Filter.limUnder (𝒰 : Filter ℕ) (diagEntry T)

/-- For every bounded operator `T : Op`, its diagonal entries converge along every ultrafilter `𝒰`
to `ultrafilterDiagState 𝒰 T`. -/
theorem tendsto_diagEntry_ultrafilterDiagState (𝒰 : Ultrafilter ℕ) (T : Op) :
    Tendsto (diagEntry T) (𝒰 : Filter ℕ) (𝓝 (ultrafilterDiagState 𝒰 T)) := by
  have hmem : ∀ᶠ k in (𝒰 : Filter ℕ), diagEntry T k ∈ Metric.closedBall (0 : ℂ) ‖T‖ :=
    Eventually.of_forall fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_diagEntry_le T k
  have hle : Filter.map (diagEntry T) (𝒰 : Filter ℕ) ≤ 𝓟 (Metric.closedBall (0 : ℂ) ‖T‖) :=
    Filter.le_principal_iff.mpr hmem
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).ultrafilter_le_nhds
    (𝒰.map (diagEntry T)) hle
  exact tendsto_nhds_limUnder ⟨z, hz⟩

theorem ultrafilterDiagState_add (𝒰 : Ultrafilter ℕ) (S T : Op) :
    ultrafilterDiagState 𝒰 (S + T) =
      ultrafilterDiagState 𝒰 S + ultrafilterDiagState 𝒰 T := by
  have h1 := tendsto_diagEntry_ultrafilterDiagState 𝒰 S
  have h2 := tendsto_diagEntry_ultrafilterDiagState 𝒰 T
  have h12 : Tendsto (diagEntry (S + T)) (𝒰 : Filter ℕ)
      (𝓝 (ultrafilterDiagState 𝒰 S + ultrafilterDiagState 𝒰 T)) := by
    have heq : diagEntry (S + T) = fun k => diagEntry S k + diagEntry T k := by
      funext k; exact diagEntry_add S T k
    rw [heq]
    exact h1.add h2
  exact tendsto_nhds_unique (tendsto_diagEntry_ultrafilterDiagState 𝒰 (S + T)) h12

theorem ultrafilterDiagState_smul (𝒰 : Ultrafilter ℕ) (c : ℂ) (T : Op) :
    ultrafilterDiagState 𝒰 (c • T) = c * ultrafilterDiagState 𝒰 T := by
  have h1 := tendsto_diagEntry_ultrafilterDiagState 𝒰 T
  have hc : Tendsto (diagEntry (c • T)) (𝒰 : Filter ℕ) (𝓝 (c * ultrafilterDiagState 𝒰 T)) := by
    have heq : diagEntry (c • T) = fun k => c * diagEntry T k := by
      funext k; exact diagEntry_smul c T k
    rw [heq]
    exact tendsto_const_nhds.mul h1
  exact tendsto_nhds_unique (tendsto_diagEntry_ultrafilterDiagState 𝒰 (c • T)) hc

theorem ultrafilterDiagState_one (𝒰 : Ultrafilter ℕ) :
    ultrafilterDiagState 𝒰 1 = 1 := by
  have h1 : Tendsto (diagEntry (1 : Op)) (𝒰 : Filter ℕ) (𝓝 (1 : ℂ)) := by
    have heq : diagEntry (1 : Op) = fun _ => (1 : ℂ) := by
      funext k; simp [diagEntry, basisVec_apply]
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_diagEntry_ultrafilterDiagState 𝒰 1) h1

theorem ultrafilterDiagState_star (𝒰 : Ultrafilter ℕ) (T : Op) :
    ultrafilterDiagState 𝒰 (star T) = starRingEnd ℂ (ultrafilterDiagState 𝒰 T) := by
  have h1 := tendsto_diagEntry_ultrafilterDiagState 𝒰 T
  have hs : Tendsto (diagEntry (star T)) (𝒰 : Filter ℕ)
      (𝓝 (starRingEnd ℂ (ultrafilterDiagState 𝒰 T))) := by
    have heq : diagEntry (star T) = fun k => starRingEnd ℂ (diagEntry T k) := by
      funext k; exact diagEntry_star T k
    rw [heq]
    exact (Complex.continuous_conj.tendsto _).comp h1
  exact tendsto_nhds_unique (tendsto_diagEntry_ultrafilterDiagState 𝒰 (star T)) hs

theorem ultrafilterDiagState_mul_of_isDiagonal (𝒰 : Ultrafilter ℕ) {S T : Op}
    (hS : IsDiagonal S) (hT : IsDiagonal T) :
    ultrafilterDiagState 𝒰 (S * T) =
      ultrafilterDiagState 𝒰 S * ultrafilterDiagState 𝒰 T := by
  have h1 := tendsto_diagEntry_ultrafilterDiagState 𝒰 S
  have h2 := tendsto_diagEntry_ultrafilterDiagState 𝒰 T
  have hm : Tendsto (diagEntry (S * T)) (𝒰 : Filter ℕ)
      (𝓝 (ultrafilterDiagState 𝒰 S * ultrafilterDiagState 𝒰 T)) := by
    have heq : diagEntry (S * T) = fun k => diagEntry S k * diagEntry T k := by
      funext k
      rw [diagEntry, hS.mul_apply_basisVec hT k, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
      simp
    rw [heq]
    exact h1.mul h2
  exact tendsto_nhds_unique (tendsto_diagEntry_ultrafilterDiagState 𝒰 (S * T)) hm

theorem ultrafilterDiagState_nonneg_star_mul_self (𝒰 : Ultrafilter ℕ) (T : Op) :
    0 ≤ ultrafilterDiagState 𝒰 (star T * T) := by
  have hlim := tendsto_diagEntry_ultrafilterDiagState 𝒰 (star T * T)
  have hre_nonneg : ∀ k : ℕ, 0 ≤ (diagEntry (star T * T) k).re := fun k => by
    have h1 : diagEntry (star T * T) k = ((‖T (basisVec k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [diagEntry, ← inner_basisVec_left]
      change inner ℂ (basisVec k) ((star T) (T (basisVec k))) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [h1, Complex.ofReal_re]
    positivity
  have him_zero : ∀ k : ℕ, (diagEntry (star T * T) k).im = 0 := fun k => by
    have h1 : diagEntry (star T * T) k = ((‖T (basisVec k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [diagEntry, ← inner_basisVec_left]
      change inner ℂ (basisVec k) ((star T) (T (basisVec k))) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [h1, Complex.ofReal_im]
  have hre : 0 ≤ (ultrafilterDiagState 𝒰 (star T * T)).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) (Eventually.of_forall hre_nonneg)
  have hconst : (Complex.im ∘ diagEntry (star T * T)) = fun _ => (0 : ℝ) := funext him_zero
  have him : (ultrafilterDiagState 𝒰 (star T * T)).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
      (by rw [hconst]; exact tendsto_const_nhds)
  rw [Complex.le_def]
  exact ⟨hre, him.symm⟩

theorem isDiagonalState_ultrafilterDiagState (𝒰 : Ultrafilter ℕ) :
    IsDiagonalState (ultrafilterDiagState 𝒰) :=
  ⟨fun S T _ _ => ultrafilterDiagState_add 𝒰 S T,
   fun c T _ => ultrafilterDiagState_smul 𝒰 c T,
   ultrafilterDiagState_one 𝒰,
   fun T _ => ultrafilterDiagState_nonneg_star_mul_self 𝒰 T⟩

/-- **Every ultrafilter diagonal limit is a pure diagonal state on the atomic masa `ℓ^∞`.**
Proved directly from multiplicativity on `IsDiagonal` + pre-GNS Cauchy–Schwarz
(`IsStateOn.norm_map_star_mul_sq_le`), with no Stone–Čech or Gelfand machinery. -/
theorem isPureDiagonalState_ultrafilterDiagState (𝒰 : Ultrafilter ℕ) :
    IsPureDiagonalState (ultrafilterDiagState 𝒰) := by
  refine ⟨isDiagonalState_ultrafilterDiagState 𝒰, ?_⟩
  intro φ₁ φ₂ hφ₁ hφ₂ t ht0 ht1 hconv T hT
  let A : Op := T - ultrafilterDiagState 𝒰 T • (1 : Op)
  have hA : IsDiagonal A := hT.sub (isDiagonal_one.smul (ultrafilterDiagState 𝒰 T))
  have hφA : ultrafilterDiagState 𝒰 A = 0 := by
    have hAeq : A = T + (-(ultrafilterDiagState 𝒰 T)) • (1 : Op) := by
      ext v i
      simp [A, sub_eq_add_neg]
    rw [hAeq, ultrafilterDiagState_add, ultrafilterDiagState_smul, ultrafilterDiagState_one]
    ring
  have hAA : IsDiagonal (star A * A) := hA.star.mul hA
  have hφAA : ultrafilterDiagState 𝒰 (star A * A) = 0 := by
    rw [ultrafilterDiagState_mul_of_isDiagonal 𝒰 hA.star hA, ultrafilterDiagState_star,
      hφA, map_zero, zero_mul]
  have h1_nonneg : 0 ≤ φ₁ (star A * A) := hφ₁.2.2.2 A hA
  have h2_nonneg : 0 ≤ φ₂ (star A * A) := hφ₂.2.2.2 A hA
  have hconvAA : (0 : ℂ) = (t : ℂ) * φ₁ (star A * A) + ((1 - t : ℝ) : ℂ) * φ₂ (star A * A) := by
    have h := hconv (star A * A) hAA
    rw [hφAA] at h
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using h
  obtain ⟨h1re, h1im⟩ := Complex.le_def.mp h1_nonneg
  obtain ⟨h2re, h2im⟩ := Complex.le_def.mp h2_nonneg
  simp only [Complex.zero_re, Complex.zero_im] at h1re h1im h2re h2im
  have hre_eq := congrArg Complex.re hconvAA
  simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre_eq
  have h1re_zero : (φ₁ (star A * A)).re = 0 := by
    nlinarith [sub_pos.mpr ht1]
  have hφ₁AA : φ₁ (star A * A) = 0 := Complex.ext h1re_zero h1im.symm
  obtain ⟨ψ₁, hψ₁, hext₁⟩ := exists_state_extension φ₁ hφ₁
  have hcs := IsStateOn.norm_map_star_mul_sq_le (H := Ell2) hψ₁ (1 : Op) A
  rw [star_one, one_mul, one_mul, hψ₁.1, hext₁ (star A * A) hAA, hφ₁AA, norm_zero, mul_zero] at hcs
  have hψ₁A : ψ₁ A = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hcs (by positivity)))
  have hφ₁A : φ₁ A = 0 := by rw [← hext₁ A hA, hψ₁A]
  have hψ₁T : ψ₁ T = ultrafilterDiagState 𝒰 T := by
    have hsub : ψ₁ T - ultrafilterDiagState 𝒰 T * ψ₁ 1 = 0 := by
      have h := hψ₁A
      simp only [A, map_sub, map_smul, smul_eq_mul] at h
      exact h
    rw [hψ₁.1, mul_one, sub_eq_zero] at hsub
    exact hsub
  rw [← hext₁ T hT, hψ₁T]

/-- Canonical unique Kadison–Singer pure state extension on `B(ℓ²(ℕ))` associated to any
ultrafilter `𝒰 : Ultrafilter ℕ`. -/
def ultrafilterPureState (𝒰 : Ultrafilter ℕ) : Op →ₗ[ℂ] ℂ where
  toFun T := ultrafilterDiagState 𝒰 T
  map_add' S T := ultrafilterDiagState_add 𝒰 S T
  map_smul' c T := ultrafilterDiagState_smul 𝒰 c T

@[simp] theorem ultrafilterPureState_apply (𝒰 : Ultrafilter ℕ) (T : Op) :
    ultrafilterPureState 𝒰 T = Filter.limUnder (𝒰 : Filter ℕ) (diagEntry T) := rfl

theorem isState_ultrafilterPureState (𝒰 : Ultrafilter ℕ) :
    IsState (ultrafilterPureState 𝒰) :=
  ⟨ultrafilterDiagState_one 𝒰, fun T => ultrafilterDiagState_nonneg_star_mul_self 𝒰 T⟩

/-- **Uniqueness of the ultrafilter pure-state extension (via Kadison–Singer):** EVERY state `ψ`
on `B(ℓ²(ℕ))` agreeing with `ultrafilterDiagState 𝒰` on the diagonal masa equals
`ultrafilterPureState 𝒰` on ALL operators `T : Op`. -/
theorem eq_ultrafilterPureState_of_extends (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ}
    (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) :
    ψ = ultrafilterPureState 𝒰 := by
  ext T
  rw [(isPureDiagonalState_ultrafilterDiagState 𝒰).map_eq_comp_diagExpect hψ hext T]
  change ultrafilterDiagState 𝒰 (diagExpect T) = ultrafilterDiagState 𝒰 T
  unfold ultrafilterDiagState
  congr 1
  funext k
  exact diagEntry_diagExpect T k

end UltrafilterPureStates

/-! ### Section 3: Almost Mathieu Kinetic Annihilation & Shift-Covariant Green's Function -/

section AlmostMathieuKineticAndGreen

/-- Canonical bijection `ℤ ≃ ℕ` used to transport `B(ℓ²(ℤ, ℂ))` to `B(ℓ²(ℕ, ℂ))`. -/
def intEquiv : ℤ ≃ ℕ := Equiv.intEquivNat

/-- Canonical `C*`-algebra isomorphism `B(ℓ²(ℤ, ℂ)) ≃⋆ₐ[ℂ] B(ℓ²(ℕ, ℂ))`. -/
def amoOpEquiv : (EllTwo →L[ℂ] EllTwo) ≃⋆ₐ[ℂ] Op := opEquiv intEquiv

/-- The 1D kinetic (discrete Laplacian) operator `B + S` on `ℓ²(ℤ, ℂ)`. -/
def amoKineticCLM : EllTwo →L[ℂ] EllTwo := bilateralBackwardCLM + bilateralShiftCLM

theorem amoKineticCLM_apply (u : EllTwo) (n : ℤ) :
    amoKineticCLM u n = u (n + 1) + u (n - 1) := rfl

theorem isSelfAdjoint_amoKineticCLM : IsSelfAdjoint amoKineticCLM := by
  rw [IsSelfAdjoint, amoKineticCLM, ContinuousLinearMap.star_eq_adjoint, map_add,
    adjoint_bilateralShiftCLM]
  have hB : (bilateralBackwardCLM (𝕜 := ℂ))† = bilateralShiftCLM := by
    rw [← adjoint_bilateralShiftCLM, ContinuousLinearMap.adjoint_adjoint]
  rw [hB, add_comm]

theorem norm_amoKineticCLM_le : ‖amoKineticCLM‖ ≤ 2 := by
  calc ‖bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM‖
      ≤ ‖bilateralBackwardCLM (𝕜 := ℂ)‖ + ‖bilateralShiftCLM (𝕜 := ℂ)‖ := norm_add_le _ _
    _ = 1 + 1 := by rw [norm_bilateralBackwardCLM, norm_bilateralShiftCLM]
    _ = 2 := by norm_num

theorem diagEntry_amoOpEquiv_bilateralShift (k : ℕ) :
    diagEntry (amoOpEquiv bilateralShiftCLM) k = 0 := by
  rw [amoOpEquiv, diagEntry_opEquiv]
  change (unitSiteVec (intEquiv.symm k)) (intEquiv.symm k - 1) = 0
  rw [unitSiteVec_apply]
  have hne : intEquiv.symm k - 1 ≠ intEquiv.symm k := by omega
  simp [hne]

theorem diagEntry_amoOpEquiv_bilateralBackward (k : ℕ) :
    diagEntry (amoOpEquiv bilateralBackwardCLM) k = 0 := by
  rw [amoOpEquiv, diagEntry_opEquiv]
  change (unitSiteVec (intEquiv.symm k)) (intEquiv.symm k + 1) = 0
  rw [unitSiteVec_apply]
  have hne : intEquiv.symm k + 1 ≠ intEquiv.symm k := by omega
  simp [hne]

theorem diagEntry_amoOpEquiv_kinetic (k : ℕ) :
    diagEntry (amoOpEquiv amoKineticCLM) k = 0 := by
  rw [amoKineticCLM, map_add, diagEntry_add, diagEntry_amoOpEquiv_bilateralBackward,
    diagEntry_amoOpEquiv_bilateralShift, add_zero]

theorem isDiagonal_amoOpEquiv_potential (α coupling θ : ℝ) :
    IsDiagonal (amoOpEquiv (almostMathieuPotentialCLM α coupling θ)) := by
  rw [amoOpEquiv, isDiagonal_opEquiv_iff]
  intro x y hxy
  change ((almostMathieuPotential α coupling θ x : ℝ) : ℂ) * (unitSiteVec y) x = 0
  rw [unitSiteVec_apply]
  simp [hxy]

/-- **Exact Kinetic Annihilation for the Almost Mathieu Hamiltonian:** for EVERY pure diagonal
state `φ` on `B(ℓ²(ℕ))` and EVERY state extension `ψ` of `φ`:
1. `ψ` annihilates the 1D bilateral discrete Laplacian `amoKineticCLM` identically, AND
2. `ψ (amoOpEquiv (almostMathieuCLM α coupling θ)) =
     φ (amoOpEquiv (almostMathieuPotentialCLM α coupling θ))`.
Moreover, the kinetic operator is universally pavable by `paving_ell2`. -/
theorem pureState_almostMathieu_kinetic_annihilation (α coupling θ : ℝ)
    {φ : Op → ℂ} (hφ : IsPureDiagonalState φ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) :
    ψ (amoOpEquiv amoKineticCLM) = 0 ∧
      ψ (amoOpEquiv (almostMathieuCLM α coupling θ)) =
        φ (amoOpEquiv (almostMathieuPotentialCLM α coupling θ)) := by
  have hkin : ψ (amoOpEquiv amoKineticCLM) = 0 :=
    hφ.map_eq_zero_of_diagEntry hψ hext diagEntry_amoOpEquiv_kinetic
  refine ⟨hkin, ?_⟩
  have hsplit : almostMathieuCLM α coupling θ =
      amoKineticCLM + almostMathieuPotentialCLM α coupling θ := rfl
  rw [hsplit, map_add, map_add, hkin, zero_add,
    hext _ (isDiagonal_amoOpEquiv_potential α coupling θ)]

/-- Integer translation unitary `(zShiftCLM n u)(m) = u(m - n)` on `ℓ²(ℤ, ℂ)`. -/
private def zShiftCLM (n : ℤ) : EllTwo →L[ℂ] EllTwo :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun m => u (m - n), by
        apply memℓp_gen
        have h := (lp.memℓp u).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have heq : (fun m : ℤ => ‖u (m - n)‖ ^ (2 : ℝ≥0∞).toReal) =
            (fun m : ℤ => ‖u m‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑(Equiv.subRight n) := rfl
        rw [heq]
        exact (Equiv.summable_iff (Equiv.subRight n)).mpr h⟩
      map_add' := fun u v => by ext m; rfl
      map_smul' := fun c u => by ext m; rfl }
    1
    fun u => by
      rw [one_mul]
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      let v : EllTwo := ⟨fun m => u (m - n), by
        apply memℓp_gen
        have h := (lp.memℓp u).summable hpos
        have heq : (fun m : ℤ => ‖u (m - n)‖ ^ (2 : ℝ≥0∞).toReal) =
            (fun m : ℤ => ‖u m‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑(Equiv.subRight n) := rfl
        rw [heq]
        exact (Equiv.summable_iff (Equiv.subRight n)).mpr h⟩
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum hpos v
        have h2' := lp.norm_rpow_eq_tsum hpos u
        simp only [h2, Real.rpow_two] at h1 h2'
        rw [h1, h2']
        exact (Equiv.subRight n).tsum_eq fun m => ‖u m‖ ^ 2
      have hnorm : ‖v‖ = ‖u‖ := by nlinarith [norm_nonneg v, norm_nonneg u]
      exact hnorm.le

@[simp] private theorem zShiftCLM_apply (n : ℤ) (u : EllTwo) (m : ℤ) :
    zShiftCLM n u m = u (m - n) := rfl

private theorem zShiftCLM_mul (n₁ n₂ : ℤ) :
    zShiftCLM n₁ * zShiftCLM n₂ = zShiftCLM (n₁ + n₂) := by
  ext u m
  change zShiftCLM n₁ (zShiftCLM n₂ u) m = u (m - (n₁ + n₂))
  simp [zShiftCLM_apply, sub_sub]

private theorem zShiftCLM_zero : zShiftCLM 0 = 1 := by
  ext u m; simp [zShiftCLM_apply]

private theorem zShiftCLM_unitSiteVec_zero (n : ℤ) :
    zShiftCLM n (unitSiteVec 0) = unitSiteVec n := by
  ext m
  simp only [zShiftCLM_apply, unitSiteVec_apply]
  have hiff : m - n = 0 ↔ m = n := sub_eq_zero
  simp [hiff]

private theorem zShiftCLM_conj_almostMathieuCLM (α coupling θ : ℝ) (n : ℤ) :
    zShiftCLM (-n) * almostMathieuCLM α coupling θ * zShiftCLM n =
      almostMathieuCLM α coupling (θ + (n : ℝ) * α) := by
  ext u m
  change zShiftCLM (-n) (almostMathieuCLM α coupling θ (zShiftCLM n u)) m =
    almostMathieuCLM α coupling (θ + (n : ℝ) * α) u m
  rw [zShiftCLM_apply, almostMathieuCLM_apply, almostMathieuCLM_apply,
    zShiftCLM_apply, zShiftCLM_apply, zShiftCLM_apply]
  have h1 : m - -n + 1 - n = m + 1 := by omega
  have h2 : m - -n - 1 - n = m - 1 := by omega
  have h3 : m - -n - n = m := by omega
  have h4 : θ + ((m - -n : ℤ) : ℝ) * α = θ + (n : ℝ) * α + (m : ℝ) * α := by
    push_cast; ring
  rw [h1, h2, h3, h4]

private theorem zShiftCLM_conj_resolvent (α coupling θ : ℝ) (n : ℤ) {z : ℂ}
    (hz : z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)) :
    zShiftCLM (-n) * resolvent (almostMathieuCLM α coupling θ) z * zShiftCLM n =
      resolvent (almostMathieuCLM α coupling (θ + (n : ℝ) * α)) z := by
  set H := almostMathieuCLM α coupling θ
  set H' := almostMathieuCLM α coupling (θ + (n : ℝ) * α)
  set A := algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H
  set A' := algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H'
  set R := resolvent H z
  have hAR : A * R = 1 := by
    rw [show R = ↑hz.unit⁻¹ from spectrum.resolvent_eq hz]
    exact hz.mul_val_inv
  have hRA : R * A = 1 := by
    rw [show R = ↑hz.unit⁻¹ from spectrum.resolvent_eq hz]
    exact hz.val_inv_mul
  have hconjA : zShiftCLM (-n) * A * zShiftCLM n = A' := by
    dsimp only [A, A']
    rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, smul_mul_assoc, mul_one, zShiftCLM_mul, neg_add_cancel, zShiftCLM_zero,
      zShiftCLM_conj_almostMathieuCLM]
  have hprod1 : A' * (zShiftCLM (-n) * R * zShiftCLM n) = 1 := by
    rw [← hconjA]
    calc (zShiftCLM (-n) * A * zShiftCLM n) * (zShiftCLM (-n) * R * zShiftCLM n)
        = zShiftCLM (-n) * A * ((zShiftCLM n * zShiftCLM (-n)) * R) * zShiftCLM n := by
          simp only [mul_assoc]
      _ = zShiftCLM (-n) * (A * R) * zShiftCLM n := by
          rw [zShiftCLM_mul, add_neg_cancel, zShiftCLM_zero, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hAR, mul_one, zShiftCLM_mul, neg_add_cancel, zShiftCLM_zero]
  have hprod2 : (zShiftCLM (-n) * R * zShiftCLM n) * A' = 1 := by
    rw [← hconjA]
    calc (zShiftCLM (-n) * R * zShiftCLM n) * (zShiftCLM (-n) * A * zShiftCLM n)
        = zShiftCLM (-n) * R * ((zShiftCLM n * zShiftCLM (-n)) * A) * zShiftCLM n := by
          simp only [mul_assoc]
      _ = zShiftCLM (-n) * (R * A) * zShiftCLM n := by
          rw [zShiftCLM_mul, add_neg_cancel, zShiftCLM_zero, one_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hRA, mul_one, zShiftCLM_mul, neg_add_cancel, zShiftCLM_zero]
  let hu : Units (EllTwo →L[ℂ] EllTwo) :=
    ⟨A', zShiftCLM (-n) * R * zShiftCLM n, hprod1, hprod2⟩
  exact (Ring.inverse_unit hu).symm

/-- **Exact shift covariance of the diagonal Green's function:** for every `n : ℤ` and every
`z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)`,
`⟪δ_n, (z - H_{α, λ, θ})⁻¹ δ_n⟫ = -greenDiag α λ (θ + n α) z`. -/
theorem resolvent_unitSiteVec_diag_eq_neg_greenDiag (α coupling θ : ℝ) {z : ℂ}
    (hz : z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)) (n : ℤ) :
    resolvent (almostMathieuCLM α coupling θ) z (unitSiteVec n) n =
      -greenDiag α coupling (θ + (n : ℝ) * α) z := by
  have hconj := zShiftCLM_conj_resolvent α coupling θ n hz
  have happ := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (unitSiteVec 0) 0) hconj
  dsimp only at happ
  have hlhs : (zShiftCLM (-n) * resolvent (almostMathieuCLM α coupling θ) z * zShiftCLM n)
      (unitSiteVec 0) 0 =
      resolvent (almostMathieuCLM α coupling θ) z (unitSiteVec n) n := by
    change zShiftCLM (-n) (resolvent (almostMathieuCLM α coupling θ) z
      (zShiftCLM n (unitSiteVec 0))) 0 = _
    rw [zShiftCLM_unitSiteVec_zero, zShiftCLM_apply]
    simp
  unfold greenDiag resolventVec
  rw [neg_neg, ← happ, hlhs]

/-- **Uniform phase-free Herglotz lower bound:** for every `z ∈ ℂ` with `0 < z.im` and every phase
`x ∈ ℝ`, `Im G_{0,0}(z, x) ≥ z.im / (‖z‖ + 2 + 2 |λ|)² > 0`. -/
theorem greenDiag_im_ge_uniform (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im / (‖z‖ + 2 + 2 * |coupling|) ^ 2 ≤ (greenDiag α coupling x z).im := by
  rw [greenDiag_im_eq α coupling x hz.ne']
  set H := almostMathieuCLM α coupling x
  set u := resolventVec α coupling x z
  have hres := mem_resolventSet_of_im_ne_zero α coupling x hz.ne'
  have hmul : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) u = unitSiteVec 0 := by
    unfold u resolventVec
    rw [spectrum.resolvent_eq hres]
    change ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) * ↑hres.unit⁻¹) (unitSiteVec 0) = _
    rw [hres.mul_val_inv]
    rfl
  have hnormA : ‖algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H‖ ≤ ‖z‖ + 2 + 2 * |coupling| := by
    rw [Algebra.algebraMap_eq_smul_one]
    calc ‖z • (1 : EllTwo →L[ℂ] EllTwo) - H‖
        ≤ ‖z • (1 : EllTwo →L[ℂ] EllTwo)‖ + ‖H‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * ‖(1 : EllTwo →L[ℂ] EllTwo)‖ + (2 + 2 * |coupling|) := by
          rw [norm_smul]
          gcongr
          exact norm_almostMathieuCLM_le α coupling x
      _ ≤ ‖z‖ + 2 + 2 * |coupling| := by
          have h1 : ‖(1 : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          nlinarith [norm_nonneg z]
  have hMpos : 0 < ‖z‖ + 2 + 2 * |coupling| := by positivity
  have h1le : 1 ≤ (‖z‖ + 2 + 2 * |coupling|) * ‖u‖ := by
    calc (1 : ℝ) = ‖unitSiteVec 0‖ := (norm_unitSiteVec 0).symm
      _ = ‖(algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) u‖ := by rw [hmul]
      _ ≤ ‖algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ ≤ (‖z‖ + 2 + 2 * |coupling|) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hnormA (norm_nonneg u)
  have hu_ge : (‖z‖ + 2 + 2 * |coupling|)⁻¹ ≤ ‖u‖ := by
    rw [inv_le_iff_one_le_mul₀' hMpos]
    exact h1le
  have hsq : ((‖z‖ + 2 + 2 * |coupling|) ^ 2)⁻¹ ≤ ‖u‖ ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hu_ge 2
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hsq hz.le

/-- **Ultrafilter Pure-State Evaluation of the Almost Mathieu Resolvent & Strict Herglotz Bound:**
for EVERY ultrafilter `𝒰 : Ultrafilter ℕ`, ANY state `ψ` extending `ultrafilterDiagState 𝒰`, and
EVERY `z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)`:
1. `ψ (amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)) =
     lim_𝒰 (k ↦ -greenDiag α coupling (θ + intEquiv.symm k * α) z)` (linking Kadison–Singer pure
   states directly to the Kotani diagonal Green's function), AND
2. Whenever `0 < z.im`, even along FREE ultrafilters at infinity,
   `Im (-ψ (amoOpEquiv (resolvent H z))) ≥ z.im / (‖z‖ + 2 + 2 |coupling|)² > 0`. -/
theorem ultrafilterPureState_almostMathieu_resolvent (α coupling θ : ℝ)
    (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) {z : ℂ}
    (hz : z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)) :
    ψ (amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)) =
      Filter.limUnder (𝒰 : Filter ℕ)
        (fun k => -greenDiag α coupling (θ + (intEquiv.symm k : ℝ) * α) z) := by
  rw [eq_ultrafilterPureState_of_extends 𝒰 hψ hext, ultrafilterPureState_apply]
  congr 1
  funext k
  rw [amoOpEquiv, diagEntry_opEquiv]
  exact resolvent_unitSiteVec_diag_eq_neg_greenDiag α coupling θ hz (intEquiv.symm k)

theorem ultrafilterPureState_almostMathieu_resolvent_herglotz (α coupling θ : ℝ)
    (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) {z : ℂ} (hz : 0 < z.im) :
    z.im / (‖z‖ + 2 + 2 * |coupling|) ^ 2 ≤
      (-(ψ (amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)))).im := by
  have hres := mem_resolventSet_of_im_ne_zero α coupling θ hz.ne'
  rw [eq_ultrafilterPureState_of_extends 𝒰 hψ hext, ultrafilterPureState_apply]
  set R := amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)
  have hlim : Tendsto (fun k => (-(diagEntry R k)).im) (𝒰 : Filter ℕ)
      (𝓝 (-(ultrafilterDiagState 𝒰 R)).im) :=
    ((Complex.continuous_im.comp continuous_neg).tendsto _).comp
      (tendsto_diagEntry_ultrafilterDiagState 𝒰 R)
  refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  have hk : diagEntry R k = -greenDiag α coupling (θ + (intEquiv.symm k : ℝ) * α) z := by
    rw [show R = amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z) from rfl,
      amoOpEquiv, diagEntry_opEquiv]
    exact resolvent_unitSiteVec_diag_eq_neg_greenDiag α coupling θ hres (intEquiv.symm k)
  rw [hk, neg_neg]
  exact greenDiag_im_ge_uniform α coupling (θ + (intEquiv.symm k : ℝ) * α) hz

end AlmostMathieuKineticAndGreen

/-! ### Section 4: Dense & Critically Full-Measure Spectral-Gap Resolvent Paving Capstone -/

section SpectralGapPavingBridge

/-- The set of real energies `E ∈ ℝ` lying in the resolvent set (spectral gaps) of
`almostMathieuCLM α coupling θ`. -/
def realResolventSet (α coupling θ : ℝ) : Set ℝ :=
  {E : ℝ | (E : ℂ) ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)}

/-- At any real energy `E` in the resolvent set of a self-adjoint operator `H`, the resolvent
`resolvent H (E : ℂ)` is self-adjoint. -/
theorem isSelfAdjoint_resolvent_real {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H)
    {E : ℝ} (hE : (E : ℂ) ∈ resolventSet ℂ H) :
    IsSelfAdjoint (resolvent H (E : ℂ)) := by
  set A : EllTwo →L[ℂ] EllTwo := algebraMap ℂ _ (E : ℂ) - H
  set R : EllTwo →L[ℂ] EllTwo := resolvent H (E : ℂ)
  have hA : IsSelfAdjoint A := by
    have hAeq : A = (E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - H := by
      dsimp only [A]
      rw [Algebra.algebraMap_eq_smul_one]
    rw [IsSelfAdjoint, hAeq, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_smul, star_one, hH.star_eq, Complex.star_def, Complex.conj_ofReal]
  have hAR : A * R = 1 := by
    rw [show R = ↑hE.unit⁻¹ from spectrum.resolvent_eq hE]
    exact hE.mul_val_inv
  rw [IsSelfAdjoint]
  calc star R = star R * 1 := (mul_one _).symm
    _ = star R * (A * R) := by rw [hAR]
    _ = (star R * star A) * R := by rw [hA.star_eq, mul_assoc]
    _ = star (A * R) * R := by rw [star_mul]
    _ = R := by rw [hAR, star_one, one_mul]

/-- The real spectral-gap set `realResolventSet α coupling θ` is open in `ℝ`. -/
theorem isOpen_realResolventSet_almostMathieu (α coupling θ : ℝ) :
    IsOpen (realResolventSet α coupling θ) := by
  have heq : realResolventSet α coupling θ =
      Complex.ofReal ⁻¹' (spectrum ℂ (almostMathieuCLM α coupling θ))ᶜ := by
    ext E
    simp only [realResolventSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      spectrum.mem_resolventSet_iff, spectrum.mem_iff, not_not]
  rw [heq]
  exact (isCompact_spectrum_almostMathieuCLM α coupling θ).isClosed.isOpen_compl.preimage
    Complex.continuous_ofReal

/-- **Unconditional Density of Spectral Gaps (`Pillar #6A Ten Martini`):** for EVERY irrational
frequency `α`, EVERY nonzero coupling `coupling ≠ 0`, and EVERY phase `θ`, the real spectral-gap
set `realResolventSet α coupling θ` is **dense** in `ℝ`. -/
theorem dense_realResolventSet_almostMathieu {α coupling : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) (θ : ℝ) :
    Dense (realResolventSet α coupling θ) := by
  obtain ⟨H, hHop, -, -, -, htd⟩ := ten_martini_unconditional (θ := θ) hα hc
  have hEq : H = almostMathieuCLM α coupling θ := by
    ext u n
    rw [hHop u n, almostMathieuCLM_apply]
    push_cast
    ring
  rw [hEq] at htd
  rw [Metric.dense_iff]
  intro x r hr
  by_contra hnone
  push Not at hnone
  have hsub : Complex.ofReal '' Set.Ioo (x - r) (x + r) ⊆
      spectrum ℂ (almostMathieuCLM α coupling θ) := by
    rintro _ ⟨E, hE, rfl⟩
    have hball : E ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hnot : E ∉ realResolventSet α coupling θ := fun hmem =>
      Set.eq_empty_iff_forall_notMem.mp hnone E ⟨hball, hmem⟩
    rw [realResolventSet, Set.mem_ofPred_eq, spectrum.mem_resolventSet_iff] at hnot
    exact spectrum.mem_iff.mpr hnot
  have hconn : IsPreconnected (Complex.ofReal '' Set.Ioo (x - r) (x + r)) :=
    isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have hsubsing := htd _ hsub hconn
  have h1 : ((x - r / 2 : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Ioo (x - r) (x + r) :=
    ⟨x - r / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have h2 : ((x + r / 2 : ℝ) : ℂ) ∈ Complex.ofReal '' Set.Ioo (x - r) (x + r) :=
    ⟨x + r / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have heq : ((x - r / 2 : ℝ) : ℂ) = ((x + r / 2 : ℝ) : ℂ) := hsubsing h1 h2
  have hreal : x - r / 2 = x + r / 2 := Complex.ofReal_injective heq
  linarith

/-- **Critical Full-Measure Spectral Gaps (`|λ| = 1`):** for EVERY irrational `α`, critical
coupling `|coupling| = 1`, and phase `θ`, almost every real energy `E ∈ ℝ` lies in
`realResolventSet α coupling θ`. -/
theorem ae_mem_realResolventSet_critical {α coupling : ℝ}
    (hα : Irrational α) (hc : |coupling| = 1) (θ : ℝ) :
    volume (realResolventSet α coupling θ)ᶜ = 0 := by
  have hcompl : (realResolventSet α coupling θ)ᶜ =
      {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)} := by
    ext E
    simp only [Set.mem_compl_iff, realResolventSet, Set.mem_ofPred_eq,
      spectrum.mem_resolventSet_iff, spectrum.mem_iff]
  rw [hcompl]
  exact volume_real_spectrum_critical_abs_one_eq_zero hα hc θ

/-- Positive spectral distance from any resolvent point `z ∈ ρ(H_{α, λ, θ})` to the compact
nonempty spectrum `σ(H_{α, λ, θ})`. -/
theorem spectralDist_pos_of_mem_resolventSet (α coupling θ : ℝ) {z : ℂ}
    (hz : z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)) :
    0 < sInf ((dist z ·) '' spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  set S := spectrum ℂ (almostMathieuCLM α coupling θ)
  have hne : S.Nonempty := spectrum_almostMathieuCLM_nonempty α coupling θ
  have hcomp : IsCompact S := isCompact_spectrum_almostMathieuCLM α coupling θ
  obtain ⟨w₀, hw₀S, hw₀min⟩ := hcomp.exists_isMinOn hne
    (continuous_const.dist continuous_id).continuousOn
  have hnotS : z ∉ S := fun h => spectrum.mem_iff.mp h (spectrum.mem_resolventSet_iff.mp hz)
  have hpos : 0 < dist z w₀ := dist_pos.mpr fun heq => hnotS (heq ▸ hw₀S)
  have hle : dist z w₀ ≤ sInf ((dist z ·) '' S) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨w, hwS, rfl⟩
    exact hw₀min hwS
  exact hpos.trans_le hle

/-- **Gap-Level Kadison–Singer Paving + Combes–Thomas Decay + Pure-State Green's Function:**
at ANY real spectral gap energy `E ∈ realResolventSet α coupling θ`, with universal color count
`r(ε)` (independent of `E`, `α`, `coupling`, `θ`) and spectral distance
`d = dist(E, σ(H_{α, λ, θ})) > 0`:
1. `‖R(E)‖ = d⁻¹` and `‖Φ(R(E)) - E(Φ(R(E)))‖ ≤ 2 d⁻¹`,
2. **Universal `r(ε)` Kadison–Singer paving** of the infinite-bandwidth off-diagonal resolvent
   `Φ(R(E)) - E(Φ(R(E)))`,
3. **Combes–Thomas exponential off-diagonal decay** at explicit rate `η = log(1 + d / 4) > 0`:
   `‖⟪δ_m, R(E) δ_k⟫‖ ≤ 2 d⁻¹ exp(-η |m - k|)` for ALL `m k : ℤ`, AND
4. **Exact pure-state & ultrafilter Green's function evaluation** for EVERY pure diagonal state
   extension `ψ`. -/
theorem almostMathieu_gap_resolvent_paving_and_combesThomas (α coupling θ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ {E : ℝ}, E ∈ realResolventSet α coupling θ →
      let H := almostMathieuCLM α coupling θ
      let R := resolvent H (E : ℂ)
      let d := sInf ((dist (E : ℂ) ·) '' spectrum ℂ H)
      let η := Real.log (1 + d / 4)
      0 < d ∧ 0 < η ∧ ‖R‖ = d⁻¹ ∧
      ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖ ≤ 2 * d⁻¹ ∧
      (∃ col : ℕ → Fin r, ∀ j,
        ‖diagProj (col ⁻¹' {j}) * (amoOpEquiv R - diagExpect (amoOpEquiv R)) *
            diagProj (col ⁻¹' {j})‖ ≤
          ε * ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖) ∧
      (∀ m k : ℤ,
        ‖⟪unitSiteVec m, R (unitSiteVec k)⟫_ℂ‖ ≤
          2 * d⁻¹ * Real.exp (-η * |((m - k : ℤ) : ℝ)|)) ∧
      (∀ {φ : Op → ℂ}, IsPureDiagonalState φ → ∀ {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
        (∀ T, IsDiagonal T → ψ T = φ T) →
          ψ (amoOpEquiv R) = φ (diagExpect (amoOpEquiv R))) ∧
      (∀ (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
        (∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) →
          ψ (amoOpEquiv R) = Filter.limUnder (𝒰 : Filter ℕ)
            (fun k => -greenDiag α coupling (θ + (intEquiv.symm k : ℝ) * α) (E : ℂ))) := by
  obtain ⟨r, hr, hpave⟩ := paving_selfAdjoint_zeroDiag_scaled ε hε
  refine ⟨r, hr, fun {E} hE => ?_⟩
  dsimp only
  set H := almostMathieuCLM α coupling θ
  set R := resolvent H (E : ℂ)
  set d := sInf ((dist (E : ℂ) ·) '' spectrum ℂ H)
  set η := Real.log (1 + d / 4)
  have hd : 0 < d := spectralDist_pos_of_mem_resolventSet α coupling θ hE
  have hη : 0 < η := Real.log_pos (by linarith)
  have hRnorm : ‖R‖ = d⁻¹ := norm_resolvent_almostMathieuCLM hE
  have hRsa : IsSelfAdjoint R :=
    isSelfAdjoint_resolvent_real (isSelfAdjoint_almostMathieuCLM α coupling θ) hE
  have hΦRsa : IsSelfAdjoint (amoOpEquiv R) := isSelfAdjoint_opEquiv intEquiv hRsa
  have hoff_sa : IsSelfAdjoint (amoOpEquiv R - diagExpect (amoOpEquiv R)) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      hΦRsa.star_eq, (isSelfAdjoint_diagExpect hΦRsa).star_eq]
  have hoff_diag : ∀ i, diagEntry (amoOpEquiv R - diagExpect (amoOpEquiv R)) i = 0 :=
    diagEntry_sub_diagExpect (amoOpEquiv R)
  have hoff_norm : ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖ ≤ 2 * d⁻¹ := by
    calc ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖
        ≤ ‖amoOpEquiv R‖ + ‖diagExpect (amoOpEquiv R)‖ := norm_sub_le _ _
      _ ≤ ‖amoOpEquiv R‖ + ‖amoOpEquiv R‖ := by gcongr; exact norm_diagExpect_le _
      _ = 2 * d⁻¹ := by rw [amoOpEquiv, norm_opEquiv, hRnorm]; ring
  have hunit : IsUnit ((E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - H) := by
    have h := spectrum.mem_resolventSet_iff.mp hE
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hReq : (↑hunit.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = R := by
    have h1 : (↑hunit.unit⁻¹ : EllTwo →L[ℂ] EllTwo) =
        Ring.inverse ((E : ℂ) • (1 : EllTwo →L[ℂ] EllTwo) - H) :=
      (Ring.inverse_unit hunit.unit).symm
    rw [h1, ← Algebra.algebraMap_eq_smul_one]
    rfl
  have hsmall : 2 * (Real.exp η - 1) * ‖(↑hunit.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2 := by
    rw [hReq, hRnorm, show Real.exp η = 1 + d / 4 from Real.exp_log (by linarith)]
    have hcalc : 2 * (1 + d / 4 - 1) * d⁻¹ = 1 / 2 := by field_simp [hd.ne']; ring
    linarith
  refine ⟨hd, hη, hRnorm, hoff_norm, hpave _ hoff_sa hoff_diag, fun m k => ?_,
    fun {φ} hφ {ψ} hψ hext => hφ.map_eq_comp_diagExpect hψ hext (amoOpEquiv R),
    fun 𝒰 {ψ} hψ hext => ultrafilterPureState_almostMathieu_resolvent α coupling θ 𝒰 hψ hext hE⟩
  have hct := combesThomas_resolvent_inner_norm_le hunit hη.le hsmall m k
  rwa [hReq, hRnorm] at hct

/-- **Bridge 2 Rung 1 Capstone — Kadison–Singer × Unconditional Ten Martini Spectral Bridge:**
for EVERY irrational frequency `α`, EVERY nonzero coupling `coupling ≠ 0`, EVERY phase `θ ∈ ℝ`,
and EVERY paving tolerance `ε > 0`, there exists a universal coloring bound `r > 0` such that:
1. The real spectral-gap set `realResolventSet α coupling θ` is **open and dense** in `ℝ`
   (by unconditional Ten Martini),
2. Every pure diagonal state extension kills the 1D discrete Laplacian identically and projects
   `H_{α, λ, θ}` onto its diagonal potential `2 λ cos(2π(θ + nα))`,
3. At EVERY gap energy `E ∈ realResolventSet α coupling θ`, the infinite-bandwidth off-diagonal
   resolvent simultaneously obeys universal `r`-color Kadison–Singer paving, explicit
   Combes–Thomas exponential off-diagonal decay at rate `log(1 + dist(E, σ(H)) / 4)`, and exact
   pure-state & ultrafilter Kotani Green's function evaluation, AND
4. Throughout the open upper half-plane `Im z > 0`, every ultrafilter pure state (including free
   ultrafilters at infinity) obeys the strict uniform Herglotz bound
   `Im(-ψ_𝒰(Φ(R(z)))) ≥ Im z / (‖z‖ + 2 + 2 |coupling|)² > 0`. -/
theorem kadisonSinger_almostMathieu_spectral_bridge_capstone {α coupling : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (realResolventSet α coupling θ) ∧
    Dense (realResolventSet α coupling θ) ∧
    (∀ {φ : Op → ℂ}, IsPureDiagonalState φ → ∀ {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
      (∀ T, IsDiagonal T → ψ T = φ T) →
        ψ (amoOpEquiv amoKineticCLM) = 0 ∧
        ψ (amoOpEquiv (almostMathieuCLM α coupling θ)) =
          φ (amoOpEquiv (almostMathieuPotentialCLM α coupling θ))) ∧
    (∃ r : ℕ, 0 < r ∧ ∀ {E : ℝ}, E ∈ realResolventSet α coupling θ →
      let R := resolvent (almostMathieuCLM α coupling θ) (E : ℂ)
      let d := sInf ((dist (E : ℂ) ·) '' spectrum ℂ (almostMathieuCLM α coupling θ))
      0 < d ∧ ‖R‖ = d⁻¹ ∧
      (∃ col : ℕ → Fin r, ∀ j,
        ‖diagProj (col ⁻¹' {j}) * (amoOpEquiv R - diagExpect (amoOpEquiv R)) *
            diagProj (col ⁻¹' {j})‖ ≤
          ε * ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖) ∧
      (∀ m k : ℤ,
        ‖⟪unitSiteVec m, R (unitSiteVec k)⟫_ℂ‖ ≤
          2 * d⁻¹ * Real.exp (-Real.log (1 + d / 4) * |((m - k : ℤ) : ℝ)|))) ∧
    (∀ (𝒰 : Ultrafilter ℕ) {ψ : Op →ₗ[ℂ] ℂ}, IsState ψ →
      (∀ T, IsDiagonal T → ψ T = ultrafilterDiagState 𝒰 T) →
      ∀ {z : ℂ}, 0 < z.im →
        ψ (amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)) =
          Filter.limUnder (𝒰 : Filter ℕ)
            (fun k => -greenDiag α coupling (θ + (intEquiv.symm k : ℝ) * α) z) ∧
        z.im / (‖z‖ + 2 + 2 * |coupling|) ^ 2 ≤
          (-(ψ (amoOpEquiv (resolvent (almostMathieuCLM α coupling θ) z)))).im) := by
  obtain ⟨r, hr, hgap⟩ := almostMathieu_gap_resolvent_paving_and_combesThomas α coupling θ hε
  refine ⟨isOpen_realResolventSet_almostMathieu α coupling θ,
    dense_realResolventSet_almostMathieu hα hc θ,
    fun {φ} hφ {ψ} hψ hext => pureState_almostMathieu_kinetic_annihilation α coupling θ hφ hψ hext,
    ⟨r, hr, fun {E} hE => ?_⟩,
    fun 𝒰 {ψ} hψ hext {z} hz => ?_⟩
  · obtain ⟨hd, -, hRnorm, -, hpave, hct, -, -⟩ := hgap hE
    exact ⟨hd, hRnorm, hpave, hct⟩
  · have hres := mem_resolventSet_of_im_ne_zero α coupling θ hz.ne'
    exact ⟨ultrafilterPureState_almostMathieu_resolvent α coupling θ 𝒰 hψ hext hres,
      ultrafilterPureState_almostMathieu_resolvent_herglotz α coupling θ 𝒰 hψ hext hz⟩

/-- **Critical Full-Measure Kadison–Singer Resolvent Paving (`|λ| = 1`):** for EVERY irrational
`α`, critical coupling `|coupling| = 1`, phase `θ`, and tolerance `ε > 0`, there is a universal
`r > 0` such that for **Lebesgue-a.e. real energy `E ∈ ℝ`** (an open dense full-measure set),
the off-diagonal critical Almost Mathieu resolvent admits `r`-color Kadison–Singer paving AND
Combes–Thomas exponential off-diagonal decay. -/
theorem kadisonSinger_critical_almostMathieu_fullMeasure_paving {α coupling : ℝ}
    (hα : Irrational α) (hc : |coupling| = 1) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ᵐ E : ℝ ∂volume,
      E ∈ realResolventSet α coupling θ ∧
      let R := resolvent (almostMathieuCLM α coupling θ) (E : ℂ)
      let d := sInf ((dist (E : ℂ) ·) '' spectrum ℂ (almostMathieuCLM α coupling θ))
      (∃ col : ℕ → Fin r, ∀ j,
        ‖diagProj (col ⁻¹' {j}) * (amoOpEquiv R - diagExpect (amoOpEquiv R)) *
            diagProj (col ⁻¹' {j})‖ ≤
          ε * ‖amoOpEquiv R - diagExpect (amoOpEquiv R)‖) ∧
      (∀ m k : ℤ,
        ‖⟪unitSiteVec m, R (unitSiteVec k)⟫_ℂ‖ ≤
          2 * d⁻¹ * Real.exp (-Real.log (1 + d / 4) * |((m - k : ℤ) : ℝ)|)) := by
  obtain ⟨r, hr, hgap⟩ := almostMathieu_gap_resolvent_paving_and_combesThomas α coupling θ hε
  refine ⟨r, hr, ?_⟩
  have hae : ∀ᵐ E : ℝ ∂volume, E ∈ realResolventSet α coupling θ := by
    rw [ae_iff]
    exact ae_mem_realResolventSet_critical hα hc θ
  filter_upwards [hae] with E hE
  obtain ⟨-, -, -, -, hpave, hct, -, -⟩ := hgap hE
  exact ⟨hE, hpave, hct⟩

end SpectralGapPavingBridge

end MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu
