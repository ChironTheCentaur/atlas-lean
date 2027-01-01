/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapToEuclid3D
public import MathlibExt.Analysis.Scattering.TensorChartClass3D
public import MathlibExt.Analysis.Scattering.TauChartFamily3D

/-!
# ClassBridge for the shell (CHART_CLASS.md, owner "Prove uniform layer step")

For the sphere family of #1624's shell `r₀ ≤ ‖z‖ ≤ R` with foliation `x̃ = shellXt R` (= `‖z‖`
inside the ball), a margin vector `m > 0` of `TauChartFamily3D.sphereMarg` gives one chart class
`K` of `TensorChartClass3D` holding every cap whose level is in the margin class:
`r ∈ ChartClass (sphereMarg d r₀ R) m ⇒ K.Mem O r d G (shellCollar r₀ R m) (shellXt R)`.

* The collar is the open annulus `r₀ + m 2/4 < ‖z‖ < R − m 3/4`, strictly inside `‖z‖ < R` (K5).
* K6 (`cap_sub`): the closed cap region at height `η ≤ η̄` maps into `r − η ≤ ‖z‖ ≤ r + λ₂ η`
  (`norm_Ψ_ge`, `closure_region_subset`).
* Fields 3-4: `B`, `c_G`, `B_x` by compactness of the closed annulus; `c_x = 1` (`|d‖z‖| = 1`);
  `κ_min` by compactness from the strict `G`-convexity of the spheres on the open shell.
* Fields 1, 5 from the margins: `rlo = r₀ + m 2`, `rhi = R − m 3`, `K.m₄ = m 1` (indices of the
  4-component `sphereMarg`; its unit-dependent component `(1 + d) r − 1` is dropped, F6).
* **κ_max** (for any class, REVIEW_CHART_CLASS K2): `kappaMax K = B_x (1 + 3B/(2c_G))/(c_G c_x)`
  and `Mem.hess_le_kappaMax`: `Hess_G x̃ (u, u) ≤ κ_max · |dx̃| · G(u, u)` on an open collar,
  from the Koszul bound `‖Γ(a, b)‖ ≤ 3B/(2c_G) ‖a‖ ‖b‖` (`norm_chrMap_le`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellClassBridge3D

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Form3D chr e x₀ Ψ region xc ρc s₀ uhat)

/-! ## The cap region lies between the spheres `r − η` and `r + η₂` -/

section Geom

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ}

theorem norm_x₀ (hr : 0 ≤ r) : ‖x₀ O r‖ = r := by
  simp [x₀, norm_smul, abs_of_nonneg hr, e]

theorem norm_Ψ_add (hs : 0 < s₀ r d η) (w : E3) :
    ‖Ψ O r d η w + d • x₀ O r‖ = ρc r d η w := by
  simp only [Ψ, neg_add_cancel_comm]
  rw [norm_smul, LinearIsometryEquiv.norm_map, PolarCapScatChart3D.norm_uhat, mul_one,
    Real.norm_eq_abs, abs_of_pos (PolarCapScatChart3D.ρc_pos hs w)]

/-- The lower radius: `x ≥ 0` gives `‖Ψ w‖ ≥ r − η`. -/
theorem norm_Ψ_ge (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r) {w : E3}
    (hx : 0 ≤ xc r d η w) : r - η ≤ ‖Ψ O r d η w‖ := by
  have h1 := norm_Ψ_add (O := O) hs w
  have h2 : ‖Ψ O r d η w + d • x₀ O r‖ ≤ ‖Ψ O r d η w‖ + d * r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, norm_x₀ hr]
  have h3 := PolarCapScatChart3D.ρc_eq (r := r) (d := d) (η := η) w
  simp only [s₀] at h3
  linarith

theorem closure_region_subset :
    closure (region O r d η η₂) ⊆ {w | 0 ≤ xc r d η w ∧ ‖Ψ O r d η w‖ ≤ r + η₂} := by
  refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) ?_
  have hxc : Continuous (xc r d η) := by
    unfold xc; fun_prop
  have hΨ : Continuous (Ψ O r d η) := PolarCapScatChart3D.contDiff_Ψ.continuous (n := 0)
  exact (isClosed_le continuous_const hxc).inter (isClosed_le hΨ.norm continuous_const)

/-- **The closed cap region maps into the closed annulus `r − η ≤ ‖z‖ ≤ r + η₂`.** -/
theorem norm_mem_of_closure (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r) {w : E3}
    (hw : w ∈ closure (region O r d η η₂)) :
    r - η ≤ ‖Ψ O r d η w‖ ∧ ‖Ψ O r d η w‖ ≤ r + η₂ :=
  ⟨norm_Ψ_ge hs hd hr (closure_region_subset hw).1, (closure_region_subset hw).2⟩

end Geom

/-! ## Fields 3: `B` and `c_G` by compactness -/

section Metric

variable {G : Form3D}

/-- A `C⁴` bound for `G` on a compact set. -/
theorem exists_c4_bound (hG : ContDiff ℝ 4 G) {S : Set E3} (hS : IsCompact S) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ S, ∀ m ≤ 4, ‖iteratedFDeriv ℝ m G z‖ ≤ B := by
  have h : ∀ m : Fin 5, ∃ C, ∀ z ∈ S, ‖iteratedFDeriv ℝ m G z‖ ≤ C := fun m =>
    hS.exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.1 m.2)).continuousOn
  choose C hC using h
  refine ⟨∑ m, |C m|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz m hm => ?_⟩
  have h1 := hC ⟨m, by omega⟩ z hz
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))

theorem quad_smul (z v : E3) (t : ℝ) : G z (t • v) (t • v) = t ^ 2 * G z v v := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem continuous_quad (hG : Continuous G) : Continuous fun p : E3 × E3 => G p.1 p.2 p.2 :=
  ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd

/-- A coercivity constant for a metric on a compact set. -/
theorem exists_coercive (hGm : ThinCapDefs3D.SmoothMetric G) {S : Set E3} (hS : IsCompact S) :
    ∃ c > 0, ∀ z ∈ S, ∀ u, c * ‖u‖ ^ 2 ≤ G z u u := by
  rcases S.eq_empty_or_nonempty with hS0 | hSn
  · exact ⟨1, one_pos, fun z hz => by simp [hS0] at hz⟩
  have hT : IsCompact (S ×ˢ sphere (0 : E3) 1) := hS.prod (isCompact_sphere 0 1)
  have hTn : (S ×ˢ sphere (0 : E3) 1).Nonempty := by
    obtain ⟨z, hz⟩ := hSn
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).2 zero_le_one
    exact ⟨(z, v), hz, hv⟩
  have hcont := continuous_quad hGm.smooth.continuous
  obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hTn hcont.continuousOn
  have hp0 : p.2 ≠ 0 := by
    intro h; have := hp.2; simp [h] at this
  refine ⟨G p.1 p.2 p.2, CapToEuclid3D.smoothMetric_pos hGm _ _ hp0, fun z hz u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set v := ‖u‖⁻¹ • u
  have hv : (z, v) ∈ S ×ˢ sphere (0 : E3) 1 := ⟨hz, by
    simp [v, norm_smul, inv_mul_cancel₀ hn.ne']⟩
  have huv : u = ‖u‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hn.ne']
  have := hmin hv
  simp only [mem_ofPred_eq] at this
  rw [huv, quad_smul, norm_smul, norm_norm]
  have hv1 : ‖v‖ = 1 := by simpa using hv.2
  rw [hv1, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end Metric

/-! ## The foliation `‖z‖`: `C²` bounds and `|d‖z‖| = 1` away from `0` -/

section Norm

theorem hasFDerivAt_norm' {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt (by positivity)
  have he : (fun y : E3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [he, Real.sqrt_sq hn.le] at h
  convert h using 1
  ext v
  simp only [two_smul]
  simp
  field_simp
  ring

theorem fderiv_norm' {z : E3} (hz : z ≠ 0) :
    fderiv ℝ (fun y : E3 => ‖y‖) z = ‖z‖⁻¹ • innerSL ℝ z :=
  (hasFDerivAt_norm' hz).fderiv

theorem norm_fderiv_norm {z : E3} (hz : z ≠ 0) : ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ = 1 := by
  rw [fderiv_norm' hz, norm_smul, innerSL_apply_norm, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

theorem contDiffAt_norm' {n : WithTop ℕ∞} {z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ n (fun y : E3 => ‖y‖) z :=
  contDiffAt_norm ℝ hz

/-- A `C²` bound for `‖·‖` on a compact set avoiding `0`. -/
theorem exists_norm_c2_bound {S : Set E3} (hS : IsCompact S) (h0 : ∀ z ∈ S, z ≠ 0) :
    ∃ Bx, ∀ z ∈ S, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y : E3 => ‖y‖) z‖ ≤ Bx := by
  have h : ∀ m : Fin 3, ∃ C, ∀ z ∈ S, ‖iteratedFDeriv ℝ m (fun y : E3 => ‖y‖) z‖ ≤ C := fun m =>
    hS.exists_bound_of_continuousOn fun z hz =>
      ((contDiffAt_norm' (n := 2) (h0 z hz)).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_iff.1 m.2)).continuousWithinAt
  choose C hC using h
  refine ⟨∑ m, |C m|, fun z hz m hm => ?_⟩
  have h1 := hC ⟨m, by omega⟩ z hz
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))

end Norm

/-! ## Field 4: `κ_min` from the strict `G`-convexity of the spheres -/

section Convex

open TensorChartClass3D.ChartClass (hessG)

variable {G : Form3D}

/-- The explicit `G`-Hessian of `‖·‖` (second derivative as a bilinear map). -/
def hessN (G : Form3D) (z u : E3) : ℝ :=
  fderiv ℝ (fderiv ℝ fun y : E3 => ‖y‖) z u u -
    ∑ m, (∑ a, ∑ b, chr G z m a b * u a * u b) * fderiv ℝ (fun y : E3 => ‖y‖) z (e m)

theorem hessG_norm_eq {z : E3} (hz : z ≠ 0) (u : E3) :
    hessG G (fun y : E3 => ‖y‖) z u u = hessN G z u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y : E3 => ‖y‖) z :=
    ((contDiffAt_norm' (n := 2) hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  unfold hessG hessN
  congr 1
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

theorem hessN_smul (z u : E3) (t : ℝ) : hessN G z (t • u) = t ^ 2 * hessN G z u := by
  unfold hessN
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

theorem continuousOn_hessN (hG : ContDiff ℝ 4 G) (hGm : ThinCapDefs3D.SmoothMetric G) :
    ContinuousOn (fun p : E3 × E3 => hessN G p.1 p.2) {p | p.1 ≠ 0} := by
  have h1 : ContinuousOn (fun p : E3 × E3 => fderiv ℝ (fderiv ℝ fun y : E3 => ‖y‖) p.1)
      {p | p.1 ≠ 0} := fun p hp =>
    ((((contDiffAt_norm' (n := 2) hp).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.comp continuousAt_fst).continuousWithinAt
  have h2 : ContinuousOn (fun p : E3 × E3 => fderiv ℝ (fun y : E3 => ‖y‖) p.1)
      {p | p.1 ≠ 0} := fun p hp =>
    (((contDiffAt_norm' (n := 2) hp).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  have hchr : ∀ m a b, Continuous fun w => chr G w m a b := fun m a b =>
    (PolarCapScatChart3D.contDiff_chr (n := 0) (hG.of_le (by norm_num))
      (fun z a ha => CapToEuclid3D.smoothMetric_pos hGm z a ha) m a b).continuous
  have hc : ∀ a, Continuous fun p : E3 × E3 => p.2 a := fun a =>
    (PiLp.continuous_apply 2 _ a).comp continuous_snd
  unfold hessN
  refine ContinuousOn.sub ((h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd) ?_
  refine continuousOn_finsetSum _ fun m _ => ContinuousOn.mul ?_ (h2.clm_apply continuousOn_const)
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
  exact ((((hchr m a b).comp continuous_fst).mul (hc a)).mul (hc b)).continuousOn

theorem hessN_zero (z : E3) : hessN G z 0 = 0 := by simp [hessN]

/-- **`κ_min` by compactness**: strict `G`-convexity of the spheres at each point of a compact set
avoiding `0` gives one margin `κ > 0` in the unit-normal form of field 4. -/
theorem exists_kappa (hG : ContDiff ℝ 4 G) (hGm : ThinCapDefs3D.SmoothMetric G) {A : Set E3}
    (hA : IsCompact A) (h0 : ∀ z ∈ A, z ≠ 0)
    (hconv : ∀ z ∈ A, ∀ u, u ≠ 0 → fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      0 < hessG G (fun y : E3 => ‖y‖) z u u) :
    ∃ κ > 0, ∀ z ∈ A, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      κ * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * G z u u ≤ hessG G (fun y : E3 => ‖y‖) z u u := by
  set N : E3 → ℝ := fun y => ‖y‖
  set T := (A ×ˢ sphere (0 : E3) 1) ∩ (fun p : E3 × E3 => fderiv ℝ N p.1 p.2) ⁻¹' {0}
  have hsub : A ×ˢ sphere (0 : E3) 1 ⊆ {p : E3 × E3 | p.1 ≠ 0} := fun p hp => h0 _ hp.1
  have hD : ContinuousOn (fun p : E3 × E3 => fderiv ℝ N p.1 p.2) (A ×ˢ sphere (0 : E3) 1) :=
    fun p hp => ((((contDiffAt_norm' (n := 2) (h0 _ hp.1)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp continuousAt_fst).clm_apply
        continuousAt_snd).continuousWithinAt
  have hTc : IsCompact T := (hA.prod (isCompact_sphere 0 1)).of_isClosed_subset
    (hD.preimage_isClosed_of_isClosed (hA.isClosed.prod isClosed_sphere) isClosed_singleton)
    inter_subset_left
  have hunit : ∀ z ∈ A, ∀ u, u ≠ 0 → fderiv ℝ N z u = 0 →
      (z, ‖u‖⁻¹ • u) ∈ T ∧ u = ‖u‖ • (‖u‖⁻¹ • u) := fun z hz u hu hDu => by
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine ⟨⟨⟨hz, ?_⟩, ?_⟩, by simp [smul_smul, mul_inv_cancel₀ hn.ne']⟩
    · simp [norm_smul, inv_mul_cancel₀ hn.ne']
    · simp [map_smul, hDu]
  have hG0 : ∀ z u, u ≠ 0 → 0 < G z u u := CapToEuclid3D.smoothMetric_pos hGm
  have hgoal : ∀ κ, (∀ z ∈ A, ∀ v, (z, v) ∈ T → κ * G z v v ≤ hessN G z v) →
      ∀ z ∈ A, ∀ u, fderiv ℝ N z u = 0 →
        κ * ‖fderiv ℝ N z‖ * G z u u ≤ hessG G N z u u := fun κ hκ z hz u hDu => by
    rw [norm_fderiv_norm (h0 z hz), mul_one, hessG_norm_eq (h0 z hz)]
    rcases eq_or_ne u 0 with rfl | hu
    · simp [hessN_zero]
    obtain ⟨hT, hu'⟩ := hunit z hz u hu hDu
    rw [hu', quad_smul, hessN_smul]
    nlinarith [hκ z hz _ hT, sq_nonneg ‖u‖]
  rcases T.eq_empty_or_nonempty with hT0 | hTn
  · refine ⟨1, one_pos, hgoal 1 fun z _ v hv => ?_⟩
    rw [hT0] at hv; exact hv.elim
  have hf : ContinuousOn (fun p : E3 × E3 => hessN G p.1 p.2 / G p.1 p.2 p.2) T := by
    refine ContinuousOn.div ((continuousOn_hessN hG hGm).mono
      (inter_subset_left.trans hsub)) (continuous_quad hGm.smooth.continuous).continuousOn
      fun p hp => (hG0 _ _ ?_).ne'
    intro h; have := hp.1.2; simp [h] at this
  obtain ⟨p, hp, hmin⟩ := hTc.exists_isMinOn hTn hf
  have hp2 : p.2 ≠ 0 := by intro h; have := hp.1.2; simp [h] at this
  have hpos : 0 < hessN G p.1 p.2 / G p.1 p.2 p.2 := by
    refine div_pos ?_ (hG0 _ _ hp2)
    rw [← hessG_norm_eq (h0 _ hp.1.1)]
    exact hconv _ hp.1.1 _ hp2 hp.2
  refine ⟨_, hpos, hgoal _ fun z _ v hv => ?_⟩
  have h1 := hmin hv
  simp only [mem_ofPred_eq] at h1
  have hv0 : v ≠ 0 := by intro h; have := hv.1.2; simp [h] at this
  rwa [le_div_iff₀ (hG0 _ _ hv0)] at h1

end Convex

/-! ## ClassBridge for the shell -/

section Bridge

open TensorChartClass3D (ChartClass)
open TensorChartClass3D.ChartClass (hessG hcLim)
open TauChartFamily3D (sphereMarg)
open UCOnTau3D (shellXt)

/-- The class constants the shell does not determine: the scalings of field 2 and the carried
margins `m₂` (relative `H_az`) and `m₃` (angular) of 5d's `ChartClassBounds`. -/
structure ShellScalings where
  l₂ : ℝ
  lt : ℝ
  lw : ℝ
  lℓ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  lt_pos : 0 < lt
  lw_pos : 0 < lw
  lℓ_pos : 0 < lℓ
  m₂_pos : 0 < m₂
  m₃_pos : 0 < m₃
  lateral_room : lt + lw + 2 < l₂

theorem ShellScalings.l₂_pos (σ : ShellScalings) : 0 < σ.l₂ := by
  linarith [σ.lt_pos, σ.lw_pos, σ.lateral_room]

/-- The collar of the shell family: the open annulus `r₀ + m 2/4 < ‖z‖ < R − m 3/4`, strictly
inside `‖z‖ < R` where `shellXt R = ‖·‖` (K5). -/
def shellCollar (r₀ R : ℝ) (m : Fin 4 → ℝ) : Set E3 := {z | r₀ + m 2 / 4 < ‖z‖ ∧ ‖z‖ < R - m 3 / 4}

/-- Its closure's ambient annulus (compact). -/
def shellAnn (r₀ R : ℝ) (m : Fin 4 → ℝ) : Set E3 :=
  {z | r₀ + m 2 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ R - m 3 / 4}

theorem isOpen_shellCollar (r₀ R : ℝ) (m : Fin 4 → ℝ) : IsOpen (shellCollar r₀ R m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isCompact_shellAnn (r₀ R : ℝ) (m : Fin 4 → ℝ) : IsCompact (shellAnn r₀ R m) :=
  (isCompact_closedBall (0 : E3) (R - m 3 / 4)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => by simpa using hz.2

theorem shellCollar_subset (r₀ R : ℝ) (m : Fin 4 → ℝ) : shellCollar r₀ R m ⊆ shellAnn r₀ R m :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem shellXt_eventuallyEq {r₀ R : ℝ} {m : Fin 4 → ℝ} (hm4 : 0 < m 3) {z : E3}
    (hz : z ∈ shellCollar r₀ R m) : shellXt R =ᶠ[𝓝 z] fun y => ‖y‖ :=
  Filter.eventually_of_mem ((isOpen_shellCollar r₀ R m).mem_nhds hz) fun y hy => by
    have : ‖y‖ < R := by linarith [hy.2]
    simp [shellXt, this]

theorem hessG_congr {G : Form3D} {f g : E3 → ℝ} {z : E3} (h : f =ᶠ[𝓝 z] g) (u v : E3) :
    hessG G f z u v = hessG G g z u v := by
  have h1 : (fun y => fderiv ℝ f y u) =ᶠ[𝓝 z] fun y => fderiv ℝ g y u :=
    (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [hy]
  unfold hessG
  rw [h1.fderiv_eq, h.fderiv_eq]

/-- **ClassBridge for #1624's shell.** For the sphere family of the shell `r₀ ≤ ‖z‖ ≤ R`, with a
`C⁴` metric `G` whose spheres are strictly `G`-convex on the open shell, every margin vector
`m > 0` of `sphereMarg d r₀ R` (with a nonempty level range) has one class `K`, with
`rlo = r₀ + m 2`, `rhi = R − m 3`, `d` fixed, `K.m₄ = m 1` and
`η̄ = min (m 2/2) (m 3/(2λ₂))` (margin indices of the 4-component `sphereMarg`, F6), holding
every cap `(O, r, d, G)` whose level `r` is in the margin class, with the collar
`shellCollar r₀ R m` and the foliation `shellXt R`. -/
theorem shell_classBridge_of_consts (σ : ShellScalings) {d r₀ R : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr₀ : 0 ≤ r₀) {G : Form3D} (hG : ContDiff ℝ 4 G) (hGm : ThinCapDefs3D.SmoothMetric G)
    {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (hle : r₀ + m 2 ≤ R - m 3)
    {κ cG : ℝ} (hκ : 0 < κ) (hcG : 0 < cG)
    (hcoer : ∀ z ∈ shellAnn r₀ R m, ∀ u, cG * ‖u‖ ^ 2 ≤ G z u u)
    (hconvκ : ∀ z ∈ shellAnn r₀ R m, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      κ * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * G z u u ≤ hessG G (fun y : E3 => ‖y‖) z u u)
    (hceil : d / ((1 + d) * (r₀ + m 2)) < κ * cG) :
    ∃ K : ChartClass, K.rlo = r₀ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧ K.dhi = d ∧
      K.l₂ = σ.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧ K.κmin = κ ∧
      K.cG = cG ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₀ R) m →
        K.Mem O r d G (shellCollar r₀ R m) (shellXt R) := by
  set A := shellAnn r₀ R m
  set U := shellCollar r₀ R m
  have hA := isCompact_shellAnn r₀ R m
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h => by
    have := hz.1; rw [h, norm_zero] at this; linarith [hm 2]
  have hAsh : ∀ z ∈ A, r₀ < ‖z‖ ∧ ‖z‖ < R := fun z hz =>
    ⟨by linarith [hz.1, hm 2], by linarith [hz.2, hm 3]⟩
  obtain ⟨B, hB0, hB⟩ := exists_c4_bound hG hA
  obtain ⟨Bx, hBx⟩ := exists_norm_c2_bound hA hA0
  have hl₂ := σ.l₂_pos
  refine ⟨{
      rlo := r₀ + m 2
      rhi := R - m 3
      dlo := d
      dhi := d
      l₂ := σ.l₂
      lt := σ.lt
      lw := σ.lw
      lℓ := σ.lℓ
      B := B
      cG := cG
      xext := min (m 2) (m 3) / 2
      κmin := κ
      Bx := Bx
      cx := 1
      m₂ := σ.m₂
      m₃ := σ.m₃
      m₄ := m 1
      ηbar := min (m 2 / 2) (m 3 / (2 * σ.l₂))
      rlo_pos := by linarith [hm 2]
      rlo_le := hle
      dlo_pos := hd
      dlo_le := le_rfl
      dhi_le_one := hd1
      lt_pos := σ.lt_pos
      lw_pos := σ.lw_pos
      lℓ_pos := σ.lℓ_pos
      lateral_room := σ.lateral_room
      B_nonneg := hB0
      cG_pos := hcG
      xext_pos := by have := lt_min (hm 2) (hm 3); linarith
      κmin_pos := hκ
      cx_pos := one_pos
      m₂_pos := σ.m₂_pos
      m₃_pos := σ.m₃_pos
      m₄_pos := hm 1
      ηbar_pos := lt_min (by linarith [hm 2]) (by have := hm 3; positivity)
      d_ceiling := hceil },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun O r hr => ?_⟩
  have h2 : m 1 ≤ ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2 := by simpa [sphereMarg] using hr 1
  have h3 : m 2 ≤ r - r₀ := by simpa [sphereMarg] using hr 2
  have h4 : m 3 ≤ R - r := by simpa [sphereMarg] using hr 3
  have hr0 : 0 ≤ r := by linarith [hm 2]
  have heq : ∀ z ∈ U, shellXt R =ᶠ[𝓝 z] fun y => ‖y‖ := fun z hz =>
    shellXt_eventuallyEq (hm 3) hz
  have hUA : U ⊆ A := shellCollar_subset r₀ R m
  have hxe3 : min (m 2) (m 3) / 2 ≤ m 2 / 2 := by have := min_le_left (m 2) (m 3); linarith
  have hxe4 : min (m 2) (m 3) / 2 ≤ m 3 / 2 := by have := min_le_right (m 2) (m 3); linarith
  refine
    { rr_mem := ⟨by linarith, by linarith⟩
      collar_ball := fun z hz => ?_
      d_mem := ⟨le_rfl, le_rfl⟩
      smooth := hG
      metric := hGm
      symm := hGm.symm
      c4 := fun z hz m hm => hB z (hUA hz) m hm
      coercive := fun z hz u => hcoer z (hUA hz) u
      xt_smooth := fun z hz =>
        ((contDiffAt_norm' (n := 2) (hA0 z (hUA hz))).congr_of_eventuallyEq
          (heq z hz)).contDiffWithinAt
      xt_c2 := fun z hz k hk => by
        rw [((heq z hz).iteratedFDeriv ℝ k).eq_of_nhds]
        exact hBx z (hUA hz) k hk
      xt_grad := fun z hz => by
        change (1 : ℝ) ≤ _
        rw [(heq z hz).fderiv_eq, norm_fderiv_norm (hA0 z (hUA hz))]
      convex := fun z hz u hu => by
        rw [(heq z hz).fderiv_eq] at hu ⊢
        rw [hessG_congr (heq z hz)]
        exact hconvκ z (hUA hz) u hu
      hc_margin := by
        change m 1 ≤ hcLim r d
        have : hcLim r d = ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2 := by unfold hcLim; ring
        rw [this]; exact h2
      cap_sub := fun η hη z hz => ?_ }
  · have hd' : dist z (x₀ O r) < min (m 2) (m 3) / 2 := hz
    have h1 := norm_sub_norm_le z (x₀ O r)
    have h1' := norm_sub_norm_le (x₀ O r) z
    rw [norm_x₀ hr0, ← dist_eq_norm] at h1 h1'
    rw [dist_comm] at h1'
    constructor <;> linarith
  · obtain ⟨w, hw, rfl⟩ := hz
    have hη1 : η ≤ m 2 / 2 := hη.2.trans (min_le_left _ _)
    have hη2 : η ≤ m 3 / (2 * σ.l₂) := hη.2.trans (min_le_right _ _)
    have hl : σ.l₂ * η ≤ m 3 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * σ.l₂)).1 hη2; nlinarith
    have hs : 0 < s₀ r d η := by
      simp only [s₀]; nlinarith [hm 2, hη.1]
    obtain ⟨hlo, hhi⟩ := norm_mem_of_closure (O := O) hs hd.le hr0 hw
    exact ⟨by linarith [hm 2], by linarith [hm 3]⟩


/-- The explicit-constant bridge (`shell_classBridge_of_consts` without the exported `κ_min = κ`,
`c_G = c_G`). -/
theorem shell_classBridge_of (σ : ShellScalings) {d r₀ R : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr₀ : 0 ≤ r₀) {G : Form3D} (hG : ContDiff ℝ 4 G) (hGm : ThinCapDefs3D.SmoothMetric G)
    {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (hle : r₀ + m 2 ≤ R - m 3)
    {κ cG : ℝ} (hκ : 0 < κ) (hcG : 0 < cG)
    (hcoer : ∀ z ∈ shellAnn r₀ R m, ∀ u, cG * ‖u‖ ^ 2 ≤ G z u u)
    (hconvκ : ∀ z ∈ shellAnn r₀ R m, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      κ * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * G z u u ≤ hessG G (fun y : E3 => ‖y‖) z u u)
    (hceil : d / ((1 + d) * (r₀ + m 2)) < κ * cG) :
    ∃ K : ChartClass, K.rlo = r₀ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧ K.dhi = d ∧
      K.l₂ = σ.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₀ R) m →
        K.Mem O r d G (shellCollar r₀ R m) (shellXt R) := by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, -, -, h8⟩ :=
    shell_classBridge_of_consts σ hd hd1 hr₀ hG hGm hm hle hκ hcG hcoer hconvκ hceil
  exact ⟨K, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **ClassBridge for #1624's shell.** For the sphere family of the shell `r₀ ≤ ‖z‖ ≤ R`, with a
`C⁴` metric `G` whose spheres are strictly `G`-convex on the open shell, and every
pair of end margins `a, b > 0` (with `r₀ + a ≤ R − b`), there is a depth ceiling `d₀ > 0` such
that for every cap depth `d ∈ (0, min d₀ 1]` and every margin vector `m > 0` with `m₂ = a`,
`m₃ = b` (so `m₀, m₁` may be read off the levels of depth `d`), one class `K` (with
`rlo = r₀ + m₂`, `rhi = R − m₃`, `d` fixed, `m₄ = m₁`,
`η̄ = min (m₂/2) (m₃/(2λ₂))`; 4-component `sphereMarg`, F6) holds every cap `(O, r, d, G)`
whose level `r` is in the margin class `sphereMarg d r₀ R`. The convexity and coercivity constants
`κ, c_G` come from compactness of the annulus (they do not depend on `d`), so `d₀ = κ c_G rlo / 2`
meets the class's d-ceiling `d / ((1 + d) rlo) < κ c_G`. With explicit `κ, c_G`, use
`shell_classBridge_of`. -/
theorem shell_classBridge (σ : ShellScalings) {r₀ R : ℝ}
    (hr₀ : 0 ≤ r₀) {G : Form3D} (hG : ContDiff ℝ 4 G) (hGm : ThinCapDefs3D.SmoothMetric G)
    (hconv : ∀ z : E3, r₀ < ‖z‖ → ‖z‖ < R → ∀ u, u ≠ 0 →
      fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 → 0 < hessG G (fun y : E3 => ‖y‖) z u u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : r₀ + a ≤ R - b) :
    ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ → d ≤ 1 → ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) → m 2 = a →
    m 3 = b →
    ∃ K : ChartClass, K.rlo = r₀ + m 2 ∧ K.rhi = R - m 3 ∧ K.dlo = d ∧ K.dhi = d ∧
      K.l₂ = σ.l₂ ∧ K.m₄ = m 1 ∧ K.ηbar = min (m 2 / 2) (m 3 / (2 * σ.l₂)) ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ UniformLayerStep3D.ChartClass (sphereMarg d r₀ R) m →
        K.Mem O r d G (shellCollar r₀ R m) (shellXt R) := by
  set A : Set E3 := {z | r₀ + a / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ R - b / 4}
  have hAeq : ∀ m : Fin 4 → ℝ, m 2 = a → m 3 = b → shellAnn r₀ R m = A := by
    intro m h3 h4; simp only [shellAnn, h3, h4, A]
  have hA : IsCompact A := by
    rw [← hAeq ![0, 0, a, b] rfl rfl]; exact isCompact_shellAnn _ _ _
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h => by
    have := hz.1; rw [h, norm_zero] at this; linarith
  have hAsh : ∀ z ∈ A, r₀ < ‖z‖ ∧ ‖z‖ < R := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨cG, hcG, hcoer⟩ := exists_coercive hGm hA
  obtain ⟨κ, hκ, hconvκ⟩ := exists_kappa hG hGm hA hA0 fun z hz =>
    hconv z (hAsh z hz).1 (hAsh z hz).2
  have hrlo : 0 < r₀ + a := by linarith
  refine ⟨κ * cG * (r₀ + a) / 2, by positivity, fun d hd hdd hd1 m hm h3 h4 => ?_⟩
  have hle' : r₀ + m 2 ≤ R - m 3 := by rw [h3, h4]; exact hle
  refine shell_classBridge_of σ hd hd1 hr₀ hG hGm hm hle' hκ hcG
    (by rw [hAeq m h3 h4]; exact hcoer) (by rw [hAeq m h3 h4]; exact hconvκ) ?_
  rw [h3]
  have h1 : d / ((1 + d) * (r₀ + a)) ≤ d / (r₀ + a) :=
    div_le_div_of_nonneg_left hd.le hrlo (by nlinarith)
  have h2 : d / (r₀ + a) ≤ κ * cG / 2 := by
    rw [div_le_iff₀ hrlo]; linarith
  have : 0 < κ * cG := by positivity
  linarith

end Bridge

/-! ## Non-vacuity: the Euclidean metric makes the spheres strictly convex -/

section Witness

open TensorChartClass3D.ChartClass (hessG)

/-- `D²‖·‖(z)(u, v) = ⟨u, v⟩/‖z‖ − ⟨z, u⟩⟨z, v⟩/‖z‖³`. -/
theorem fderiv_fderiv_norm {z : E3} (hz : z ≠ 0) (u v : E3) :
    fderiv ℝ (fderiv ℝ fun y : E3 => ‖y‖) z u v =
      ‖z‖⁻¹ * inner ℝ v u - (‖z‖ ^ 2)⁻¹ * (‖z‖⁻¹ * inner ℝ z u) * inner ℝ z v := by
  have hev : (fderiv ℝ fun y : E3 => ‖y‖) =ᶠ[𝓝 z] fun y => ‖y‖⁻¹ • innerSL ℝ y :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun y hy => fderiv_norm' hy
  rw [hev.fderiv_eq]
  have hc := (hasFDerivAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.2 hz)).comp z (hasFDerivAt_norm' hz)
  have hD := HasFDerivAt.fun_smul (c := fun y : E3 => ‖y‖⁻¹) (f := fun y : E3 => innerSL ℝ y) hc
    (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).hasFDerivAt
  rw [hD.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm u v, show (innerSL ℝ u) v = inner ℝ u v from rfl]
  ring

/-- **The Euclidean metric:** every sphere `‖z‖ = ρ > 0` is strictly convex,
`Hess ‖·‖ (u, u) = ‖u‖²/‖z‖ > 0` for tangent `u ≠ 0`. -/
theorem euclid_sphere_convex {z : E3} (hz : z ≠ 0) {u : E3} (hu : u ≠ 0)
    (ht : fderiv ℝ (fun y : E3 => ‖y‖) z u = 0) :
    0 < hessG (fun _ => innerSL ℝ) (fun y : E3 => ‖y‖) z u u := by
  rw [hessG_norm_eq hz]
  have hzu : inner ℝ z u = 0 := by
    rw [fderiv_norm' hz] at ht
    simpa [innerSL_apply_apply, norm_ne_zero_iff.2 hz] using ht
  have hchr : ∀ w m a b, chr (fun _ : E3 => innerSL ℝ) w m a b = 0 := fun w m a b => by
    simp [chr, PolarCapScatChart3D.chrL, PolarCapScatChart3D.dg]
  simp only [hessN, hchr, zero_mul, Finset.sum_const_zero, sub_zero, fderiv_fderiv_norm hz, hzu,
    mul_zero]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have : 0 < inner ℝ u u := real_inner_self_pos.2 hu
  positivity

/-- The Euclidean `Hess ‖·‖ (u, u) = ‖u‖²/‖z‖` at a tangent `u`. -/
theorem euclid_hess_tangent {z : E3} (hz : z ≠ 0) {u : E3}
    (ht : fderiv ℝ (fun y : E3 => ‖y‖) z u = 0) :
    hessG (fun _ => innerSL ℝ) (fun y : E3 => ‖y‖) z u u = ‖z‖⁻¹ * inner ℝ u u := by
  rw [hessG_norm_eq hz]
  have hzu : inner ℝ z u = 0 := by
    rw [fderiv_norm' hz] at ht
    simpa [innerSL_apply_apply, norm_ne_zero_iff.2 hz] using ht
  have hchr : ∀ w m a b, chr (fun _ : E3 => innerSL ℝ) w m a b = 0 := fun w m a b => by
    simp [chr, PolarCapScatChart3D.chrL, PolarCapScatChart3D.dg]
  simp only [hessN, hchr, zero_mul, Finset.sum_const_zero, sub_zero, fderiv_fderiv_norm hz, hzu,
    mul_zero]

/-- **Explicit convexity constant of the Euclidean shell**: `κ = 1/R` on any set of nonzero points
of norm `≤ R` (the explicit input of `shell_classBridge_of`). -/
theorem euclid_conv_const {S : Set E3} {R : ℝ} (h0 : ∀ z ∈ S, z ≠ 0) (hR : ∀ z ∈ S, ‖z‖ ≤ R) :
    ∀ z ∈ S, ∀ u, fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 →
      R⁻¹ * ‖fderiv ℝ (fun y : E3 => ‖y‖) z‖ * (fun _ => innerSL ℝ : Form3D) z u u ≤
        hessG (fun _ => innerSL ℝ) (fun y : E3 => ‖y‖) z u u := by
  intro z hz u ht
  rw [euclid_hess_tangent (h0 z hz) ht, norm_fderiv_norm (h0 z hz)]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 (h0 z hz)
  have hu : 0 ≤ inner ℝ u u := real_inner_self_nonneg
  change R⁻¹ * 1 * inner ℝ u u ≤ _
  have : R⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hn (hR z hz)
  nlinarith

end Witness

/-! ## `κ_max(K)`: the upper bend bound, a function of the class (REVIEW_CHART_CLASS K2) -/

section KappaMax

open TensorChartClass3D (ChartClass)
open TensorChartClass3D.ChartClass (hessG)
open CapToEuclid3D (chrMap)

/-- **`κ_max(K) = B_x (1 + 3B/(2c_G)) / (c_G c_x)`**:
`Hess_G x̃ (u, u) ≤ κ_max · |dx̃| · G(u, u)` on the collar of every cap of `K`
(`Mem.hess_le_kappaMax`). -/
def kappaMax (K : ChartClass) : ℝ := K.Bx * (1 + 3 * K.B / (2 * K.cG)) / (K.cG * K.cx)

theorem abs_trilin_le (T : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (a b c : E3) :
    |T a b c| ≤ ‖T‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [← Real.norm_eq_abs]
  refine ((T a b).le_opNorm c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine ((T a).le_opNorm b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact T.le_opNorm a

/-- **The Christoffel map is bounded by `3B/(2c_G)`** (Koszul formula, no matrix inverse). -/
theorem norm_chrMap_le {G : Form3D} (hGd : Differentiable ℝ G) (hsym : ∀ z a b, G z a b = G z b a)
    {z : E3} {B cG : ℝ} (hB : ‖fderiv ℝ G z‖ ≤ B) (hcG : 0 < cG)
    (hc : ∀ u, cG * ‖u‖ ^ 2 ≤ G z u u) (a b : E3) :
    ‖chrMap G z a b‖ ≤ 3 * B / (2 * cG) * ‖a‖ * ‖b‖ := by
  have hpos : ∀ u, u ≠ 0 → 0 < G z u u := fun u hu =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hu; positivity) (hc u)
  set Γ := chrMap G z a b
  have hk := CapToEuclid3D.inner_chrMap hGd hsym (CapToEuclid3D.isUnit_det_gmat_at hpos) a b Γ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h1 := abs_trilin_le (fderiv ℝ G z) a b Γ
  have h2 := abs_trilin_le (fderiv ℝ G z) b a Γ
  have h3 := abs_trilin_le (fderiv ℝ G z) Γ a b
  have hab : 0 ≤ ‖a‖ * ‖b‖ * ‖Γ‖ := by positivity
  have hGG : G z Γ Γ ≤ 3 / 2 * B * (‖a‖ * ‖b‖ * ‖Γ‖) := by
    rw [hk]
    have e1 : ‖fderiv ℝ G z‖ * ‖a‖ * ‖b‖ * ‖Γ‖ ≤ B * (‖a‖ * ‖b‖ * ‖Γ‖) := by
      rw [show ‖fderiv ℝ G z‖ * ‖a‖ * ‖b‖ * ‖Γ‖ = ‖fderiv ℝ G z‖ * (‖a‖ * ‖b‖ * ‖Γ‖) by ring]
      exact mul_le_mul_of_nonneg_right hB hab
    have e3 : ‖fderiv ℝ G z‖ * ‖Γ‖ * ‖a‖ * ‖b‖ ≤ B * (‖a‖ * ‖b‖ * ‖Γ‖) := by
      rw [show ‖fderiv ℝ G z‖ * ‖Γ‖ * ‖a‖ * ‖b‖ = ‖fderiv ℝ G z‖ * (‖a‖ * ‖b‖ * ‖Γ‖) by ring]
      exact mul_le_mul_of_nonneg_right hB hab
    have e2 : ‖fderiv ℝ G z‖ * ‖b‖ * ‖a‖ * ‖Γ‖ ≤ B * (‖a‖ * ‖b‖ * ‖Γ‖) := by
      rw [show ‖fderiv ℝ G z‖ * ‖b‖ * ‖a‖ * ‖Γ‖ = ‖fderiv ℝ G z‖ * (‖a‖ * ‖b‖ * ‖Γ‖) by ring]
      exact mul_le_mul_of_nonneg_right hB hab
    have := abs_le.1 (h1.trans e1)
    have := abs_le.1 (h2.trans e2)
    have := abs_le.1 (h3.trans e3)
    linarith
  rcases (norm_nonneg Γ).eq_or_lt with h0 | hΓ
  · rw [← h0]; positivity
  have hlin : cG * ‖Γ‖ ≤ 3 / 2 * B * (‖a‖ * ‖b‖) := by
    have := (hc Γ).trans hGG
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- `Hess_G x̃ (u, v) = D²x̃(v, u) − dx̃(Γ(u, v))` where `x̃` is `C²`. -/
theorem hessG_eq_chrMap {G : Form3D} {xt : E3 → ℝ} {z : E3} (hxt : ContDiffAt ℝ 2 xt z)
    (u v : E3) :
    hessG G xt z u v = fderiv ℝ (fderiv ℝ xt) z v u - fderiv ℝ xt z (chrMap G z u v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ xt) z :=
    (hxt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold hessG
  congr 1
  · rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  · rw [CapToEuclid3D.chrMap_apply]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]

theorem Mem.abs_hess_le {K : ChartClass} {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D}
    {Ucol : Set E3} {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) (hU : IsOpen Ucol) {z : E3}
    (hz : z ∈ Ucol) (u v : E3) :
    |hessG G xt z u v| ≤ K.Bx * (1 + 3 * K.B / (2 * K.cG)) * ‖u‖ * ‖v‖ := by
  have hxt : ContDiffAt ℝ 2 xt z := (h.xt_smooth z hz).contDiffAt (hU.mem_nhds hz)
  rw [hessG_eq_chrMap hxt]
  have hD2 : ‖fderiv ℝ (fderiv ℝ xt) z‖ ≤ K.Bx := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact h.xt_c2 z hz 2 le_rfl
  have hD1 : ‖fderiv ℝ xt z‖ ≤ K.Bx := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact h.xt_c2 z hz 1 (by norm_num)
  have hGB : ‖fderiv ℝ G z‖ ≤ K.B := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact h.c4 z hz 1 (by norm_num)
  have hΓ := norm_chrMap_le (h.smooth.differentiable (by norm_num)) h.symm hGB K.cG_pos
    (h.coercive z hz) u v
  have hA : |fderiv ℝ (fderiv ℝ xt) z v u| ≤ K.Bx * ‖u‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    refine (((fderiv ℝ (fderiv ℝ xt) z) v).le_opNorm u).trans ?_
    refine (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ xt) z).le_opNorm v)
      (norm_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_right hD2 (by positivity : (0 : ℝ) ≤ ‖v‖ * ‖u‖)
    nlinarith
  have hBx : 0 ≤ K.Bx := (norm_nonneg _).trans hD1
  have hB : |fderiv ℝ xt z (chrMap G z u v)| ≤ K.Bx * (3 * K.B / (2 * K.cG)) * ‖u‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ xt z).le_opNorm _).trans ?_
    calc ‖fderiv ℝ xt z‖ * ‖chrMap G z u v‖
        ≤ K.Bx * (3 * K.B / (2 * K.cG) * ‖u‖ * ‖v‖) :=
          mul_le_mul hD1 hΓ (norm_nonneg _) hBx
      _ = K.Bx * (3 * K.B / (2 * K.cG)) * ‖u‖ * ‖v‖ := by ring
  calc |fderiv ℝ (fderiv ℝ xt) z v u - fderiv ℝ xt z (chrMap G z u v)|
      ≤ |fderiv ℝ (fderiv ℝ xt) z v u| + |fderiv ℝ xt z (chrMap G z u v)| := abs_sub _ _
    _ ≤ K.Bx * ‖u‖ * ‖v‖ + K.Bx * (3 * K.B / (2 * K.cG)) * ‖u‖ * ‖v‖ := add_le_add hA hB
    _ = K.Bx * (1 + 3 * K.B / (2 * K.cG)) * ‖u‖ * ‖v‖ := by ring

/-- **The κ_max lemma**: on the (open) collar of every cap of `K`,
`Hess_G x̃ (u, u) ≤ κ_max(K) · |dx̃| · G(u, u)` for every `u` (tangent or not). -/
theorem Mem.hess_le_kappaMax {K : ChartClass} {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G : Form3D}
    {Ucol : Set E3} {xt : E3 → ℝ} (h : K.Mem O rr d G Ucol xt) (hU : IsOpen Ucol) {z : E3}
    (hz : z ∈ Ucol) (u : E3) :
    hessG G xt z u u ≤ kappaMax K * ‖fderiv ℝ xt z‖ * G z u u := by
  have h1 := (le_abs_self _).trans (Mem.abs_hess_le h hU hz u u)
  have hBx : 0 ≤ K.Bx := (norm_nonneg _).trans (h.xt_c2 z hz 0 (by norm_num))
  have hcG := K.cG_pos
  have hcx := K.cx_pos
  have hB := K.B_nonneg
  have hC : 0 ≤ K.Bx * (1 + 3 * K.B / (2 * K.cG)) := by positivity
  have hκ : 0 ≤ kappaMax K := by unfold kappaMax; positivity
  have hg := h.xt_grad z hz
  have hco := h.coercive z hz u
  have hkey : kappaMax K * (K.cx * K.cG) = K.Bx * (1 + 3 * K.B / (2 * K.cG)) := by
    unfold kappaMax; field_simp
  have hGu : 0 ≤ G z u u := (by positivity : (0 : ℝ) ≤ K.cG * ‖u‖ ^ 2).trans hco
  calc hessG G xt z u u ≤ K.Bx * (1 + 3 * K.B / (2 * K.cG)) * ‖u‖ * ‖u‖ := h1
    _ = kappaMax K * K.cx * (K.cG * ‖u‖ ^ 2) := by rw [← hkey]; ring
    _ ≤ kappaMax K * ‖fderiv ℝ xt z‖ * G z u u := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hg hκ) hco (by positivity) ?_
        exact mul_nonneg hκ (norm_nonneg _)

end KappaMax

/-! ## The shell's class as data (for the cap adapter of the end theorem) -/

section Data

open TensorChartClass3D (ChartClass)
open TensorChartClass3D.ChartClass (hessG)
open TauChartFamily3D (sphereMarg)
open UCOnTau3D (shellXt)

/-- The hypotheses of `shell_classBridge`, bundled. -/
structure ShellBridgeData where
  σ : ShellScalings
  d : ℝ
  r₀ : ℝ
  R : ℝ
  G : Form3D
  m : Fin 4 → ℝ
  hd : 0 < d
  hd1 : d ≤ 1
  hr₀ : 0 ≤ r₀
  hG : ContDiff ℝ 4 G
  hGm : ThinCapDefs3D.SmoothMetric G
  hconv : ∀ z : E3, r₀ < ‖z‖ → ‖z‖ < R → ∀ u, u ≠ 0 →
    fderiv ℝ (fun y : E3 => ‖y‖) z u = 0 → 0 < hessG G (fun y : E3 => ‖y‖) z u u
  hm : ∀ i, 0 < m i
  hle : r₀ + m 2 ≤ R - m 3
  /-- `d` is below the depth ceiling of `shell_classBridge` (the class's d-ceiling). -/
  hdd : d ≤ (shell_classBridge σ hr₀ hG hGm hconv (hm 2) (hm 3) hle).choose

namespace ShellBridgeData

variable (S : ShellBridgeData)

/-- The bridge at this depth. -/
theorem bridge : ∃ K : ChartClass, K.rlo = S.r₀ + S.m 2 ∧ K.rhi = S.R - S.m 3 ∧ K.dlo = S.d ∧
    K.dhi = S.d ∧ K.l₂ = S.σ.l₂ ∧ K.m₄ = S.m 1 ∧
    K.ηbar = min (S.m 2 / 2) (S.m 3 / (2 * S.σ.l₂)) ∧
    ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ),
      r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m →
        K.Mem O r S.d S.G (shellCollar S.r₀ S.R S.m) (shellXt S.R) :=
  (shell_classBridge S.σ S.hr₀ S.hG S.hGm S.hconv (S.hm 2) (S.hm 3) S.hle).choose_spec.2 S.d S.hd
    S.hdd S.hd1 S.m S.hm rfl rfl

/-- **The shell's class `K`** (`shell_classBridge`). -/
def K : ChartClass := S.bridge.choose

theorem K_ηbar : S.K.ηbar = min (S.m 2 / 2) (S.m 3 / (2 * S.σ.l₂)) :=
  S.bridge.choose_spec.2.2.2.2.2.2.1

theorem K_l₂ : S.K.l₂ = S.σ.l₂ :=
  S.bridge.choose_spec.2.2.2.2.1

/-- Every cap of a level in the margin class is a member of `K`. -/
theorem mem (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) :
    S.K.Mem O r S.d S.G (shellCollar S.r₀ S.R S.m) (shellXt S.R) :=
  S.bridge.choose_spec.2.2.2.2.2.2.2 O r hr

/-- Every admitted height has `s₀ > 0`. -/
theorem s₀_pos {r : ℝ} (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m)
    {η : ℝ} (hη : η ∈ Ioc 0 S.K.ηbar) : 0 < s₀ r S.d η := by
  have h3 : S.m 2 ≤ r - S.r₀ := by simpa [sphereMarg] using hr 2
  have hη3 : η ≤ S.m 2 / 2 := by
    have := hη.2; rw [S.K_ηbar] at this; exact this.trans (min_le_left _ _)
  have := S.hm 2
  have := S.hr₀
  have := S.hd
  simp only [s₀]
  nlinarith

/-- The image of the closed chart region at an admitted height lies in the shell's collar. -/
theorem image_closure_subset (O : E3 ≃ₗᵢ[ℝ] E3) {r : ℝ}
    (hr : r ∈ UniformLayerStep3D.ChartClass (sphereMarg S.d S.r₀ S.R) S.m) {η : ℝ}
    (hη : η ∈ Ioc 0 S.K.ηbar) :
    Ψ O r S.d η '' closure (region O r S.d η (S.K.l₂ * η)) ⊆ shellCollar S.r₀ S.R S.m :=
  (S.mem O hr).cap_sub η hη

end ShellBridgeData

end Data

/-! ## `LateralCover`'s room condition from `lateral_room` -/

/-- **`LateralCover`'s `√2 a_c < Y_c` from the class's lateral room** at the leading-order radii
of `UniformChartConstants3D.LateralCover`'s docstring, `a_c = t` and `Y_c = t √(λ₂ − λ_t − λ_w)`
(`t = √(η/c_M) > 0`): `λ₂ > λ_t + λ_w + 2` gives `√2 t < t √(λ₂ − λ_t − λ_w)`. -/
theorem sqrt_two_mul_lt_lateral (K : TensorChartClass3D.ChartClass) {t : ℝ} (ht : 0 < t) :
    √2 * t < t * √(K.l₂ - K.lt - K.lw) := by
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by linarith [K.lateral_room]))
    ht

end MathlibExt.Analysis.Scattering.ShellClassBridge3D
