/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D

/-!
# The weak space `H¹₀(B)` as a real Hilbert space (Theorem A example, step C1)

`hSpace`: the pairs `(w, G)` with `w, Gⱼ ∈ L²(ℝ³)`, `∫ w ∂ⱼθ = −∫ Gⱼ θ` for every test `θ`, and
`(w, G) = 0` a.e. off `B = ball 0 1`, encoded as a closed `ℝ`-submodule of
`L²(ℝ³; ℝ^{4×2})` (component `k = 0` is `w`, `k = j+1` is `Gⱼ`, second index real/imaginary part).
It is complete. Every `IsH10B` pair lies in it (`gradient_zero_off_ball`: the weak gradient of a
function vanishing off `B` vanishes off `B`), and every element is an `IsH10B` pair (the `L⁶` part
from `exists_eLpNorm_six_le_weak`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D

/-- The weak gradient of a function vanishing a.e. off `B` vanishes a.e. off `B`. -/
theorem gradient_zero_off_ball {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hw : MemLp w 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume)
    (hweak : ∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x)
    (h0 : ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → G j x = 0 := by
  set U : Set E3 := (closedBall (0 : E3) 1)ᶜ
  have hU : IsOpen U := isClosed_closedBall.isOpen_compl
  have hloc : LocallyIntegrableOn (G j) U volume :=
    ((hG j).locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hgc hgU => by
    set θ : E3 → ℂ := fun x => (g x : ℂ)
    have hθ : IsTest θ := ⟨Complex.ofRealCLM.contDiff.comp hg, hgc.comp_left Complex.ofReal_zero⟩
    have hpd : ∀ x, x ∉ U → pd j θ x = 0 := fun x hx => by
      have hx' : x ∉ tsupport θ := fun h => hx (hgU (tsupport_comp_subset Complex.ofReal_zero _ h))
      unfold pd
      rw [fderiv_of_notMem_tsupport ℝ hx']
      rfl
    have hl : ∫ x, w x * pd j θ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      by_cases hxU : x ∈ U
      · have : x ∉ ball (0 : E3) 1 := fun hb => hxU (by simpa [U] using ball_subset_closedBall hb)
        simp [hx this]
      · simp [hpd x hxU]
    have := hweak θ hθ j
    rw [hl, eq_comm, neg_eq_zero] at this
    simpa [θ, Complex.real_smul, mul_comm] using this)
  have hs : volume (sphere (0 : E3) 1) = 0 := Measure.addHaar_sphere volume 0 1
  have hsph : ∀ᵐ x ∂volume, x ∉ sphere (0 : E3) 1 := measure_eq_zero_iff_ae_notMem.1 hs
  filter_upwards [key, hsph] with x hx hxs hxb
  refine hx ?_
  simp only [U, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  simp only [mem_ball, dist_zero_right, not_lt] at hxb
  simp only [mem_sphere, dist_zero_right] at hxs
  exact lt_of_le_of_ne hxb (Ne.symm hxs)

/-! ### Pointwise coordinates -/

/-- The pointwise value space `ℝ^{4×2}`: `(k, 0)`, `(k, 1)` are the real and imaginary parts of
component `k` (`k = 0`: `w`; `k = j+1`: `Gⱼ`). -/
abbrev EV := EuclideanSpace ℝ (Fin 4 × Fin 2)

/-- Component `k` of a point value, as a complex number. -/
def cptL (k : Fin 4) : EV →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (k, 0)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (k, 1))

theorem cptL_apply (k : Fin 4) (v : EV) : cptL k v = (v (k, 0) : ℂ) + Complex.I * v (k, 1) := by
  simp [cptL]

theorem norm_cptL_sq (k : Fin 4) (v : EV) : ‖cptL k v‖ ^ 2 = v (k, 0) ^ 2 + v (k, 1) ^ 2 := by
  rw [cptL_apply, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem norm_sq_eq_sum_cpt (v : EV) : ‖v‖ ^ 2 = ∑ k, ‖cptL k v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_cptL_sq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

theorem norm_cptL_le (k : Fin 4) (v : EV) : ‖cptL k v‖ ≤ ‖v‖ := by
  have h : ‖cptL k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_cpt]
    exact Finset.single_le_sum (f := fun i => ‖cptL i v‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The point value with components `c k`. -/
def mkV (c : Fin 4 → ℂ) : EV :=
  WithLp.toLp 2 fun p => if p.2 = 0 then (c p.1).re else (c p.1).im

theorem cptL_mkV (c : Fin 4 → ℂ) (k : Fin 4) : cptL k (mkV c) = c k := by
  rw [cptL_apply]
  apply Complex.ext <;> simp [mkV]

theorem norm_mkV_sq (c : Fin 4 → ℂ) : ‖mkV c‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
  rw [norm_sq_eq_sum_cpt]; simp only [cptL_mkV]

theorem eq_zero_of_cptL {v : EV} (h : ∀ k, cptL k v = 0) : v = 0 := by
  have : ‖v‖ ^ 2 = 0 := by rw [norm_sq_eq_sum_cpt]; simp [h]
  simpa using this

/-! ### Cauchy–Schwarz in `L²` -/

/-- `∫ f g ≤ ‖f‖₂ ‖g‖₂` for real `f, g ∈ L²(ℝ³)`. -/
theorem integral_mul_le_two {f g : E3 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, f x * g x ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  set F := hf.toLp f
  set G := hg.toLp g
  have h := real_inner_le_norm F G
  rw [MeasureTheory.L2.inner_def] at h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_congr_ae hg.coeFn_toLp] at h
  refine le_of_eq_of_le ?_ h
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [Real.inner_apply, h1, h2, mul_comm]

/-! ### The ambient space -/

/-- The ambient real Hilbert space `L²(ℝ³; ℝ^{4×2})`. -/
abbrev VS := Lp EV 2 (volume : Measure E3)

theorem memLp_cpt (U : VS) (k : Fin 4) : MemLp (fun x => cptL k (U x)) 2 volume :=
  (cptL k).comp_memLp' (Lp.memLp U)

theorem memLp_norm (U : VS) : MemLp (fun x => ‖U x‖) 2 volume := (Lp.memLp U).norm

theorem eLpNorm_norm_toReal (U : VS) : (eLpNorm (fun x => ‖U x‖) 2 volume).toReal = ‖U‖ := by
  rw [eLpNorm_norm _ (Lp.memLp U).aestronglyMeasurable, Lp.norm_def]

/-- `‖∫ cₖ(U) φ‖ ≤ ‖U‖ ‖φ‖₂`. -/
theorem norm_integral_cpt_mul_le (U : VS) (k : Fin 4) {φ : E3 → ℂ} (hφ : MemLp φ 2 volume) :
    ‖∫ x, cptL k (U x) * φ x‖ ≤ ‖U‖ * (eLpNorm φ 2 volume).toReal := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖cptL k (U x) * φ x‖ ≤ ∫ x, ‖U x‖ * ‖φ x‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
          (Eventually.of_forall fun x => ?_)
        · exact memLp_one_iff_integrable.1 ((memLp_norm U).mul hφ.norm)
        · dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_cptL_le k _) (norm_nonneg _)
    _ ≤ _ := by
        have := integral_mul_le_two (memLp_norm U) hφ.norm
        rwa [eLpNorm_norm_toReal, eLpNorm_norm _ hφ.aestronglyMeasurable] at this

theorem integrable_cpt_mul (U : VS) (k : Fin 4) {φ : E3 → ℂ} (hφ : MemLp φ 2 volume) :
    Integrable (fun x => cptL k (U x) * φ x) :=
  memLp_one_iff_integrable.1 ((memLp_cpt U k).mul hφ)

/-- The functional `U ↦ ∫ cₖ(U) φ`, continuous on `VS`. -/
def pairL (k : Fin 4) {φ : E3 → ℂ} (hφ : MemLp φ 2 volume) : VS →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun U => ∫ x, cptL k (U x) * φ x
      map_add' := fun U V => by
        rw [← integral_add (integrable_cpt_mul U k hφ) (integrable_cpt_mul V k hφ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add U V] with x hx
        rw [hx, Pi.add_apply, map_add, add_mul]
      map_smul' := fun c U => by
        simp only [RingHom.id_apply]
        rw [show c • ∫ x, cptL k (U x) * φ x = ∫ x, (c : ℂ) * (cptL k (U x) * φ x) by
          rw [integral_const_mul]; rfl]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c U] with x hx
        rw [hx, Pi.smul_apply, map_smul, Complex.real_smul, mul_assoc] }
    (eLpNorm φ 2 volume).toReal fun U => by
      rw [mul_comm]; exact norm_integral_cpt_mul_le U k hφ

theorem pairL_apply (k : Fin 4) {φ : E3 → ℂ} (hφ : MemLp φ 2 volume) (U : VS) :
    pairL k hφ U = ∫ x, cptL k (U x) * φ x := rfl

/-! ### Tests -/

theorem IsTest.memLp_two {θ : E3 → ℂ} (h : IsTest θ) : MemLp θ 2 volume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

theorem IsTest.memLp_pd {θ : E3 → ℂ} (h : IsTest θ) (j : Fin 3) : MemLp (pd j θ) 2 volume :=
  ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (h.2.fderiv_apply (𝕜 := ℝ) _)

/-! ### The space -/

/-- The weak-gradient functional of a test `θ` in direction `j`: `∫ c₀(U) ∂ⱼθ + ∫ c_{j+1}(U) θ`. -/
def wkL {θ : E3 → ℂ} (hθ : IsTest θ) (j : Fin 3) : VS →L[ℝ] ℂ :=
  pairL 0 (IsTest.memLp_pd hθ j) + pairL j.succ (IsTest.memLp_two hθ)

/-- The set of `U` vanishing a.e. off `B` is closed. -/
theorem isClosed_zero_off_ball :
    IsClosed {U : VS | ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → U x = 0} := by
  refine IsSeqClosed.isClosed fun {u U} hu hlim => ?_
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u U).1 hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume, ∀ n, x ∉ ball (0 : E3) 1 → u n x = 0 := ae_all_iff.2 hu
  filter_upwards [hae, hall] with x hx hz hxB
  refine tendsto_nhds_unique hx ?_
  simp only [hz _ hxB]
  exact tendsto_const_nhds

/-- **The weak space `H¹₀(B)`**: weak gradient identity against every test, and vanishing a.e.
off `B`. -/
def hSpace : Submodule ℝ VS where
  carrier := {U | (∀ θ (hθ : IsTest θ) j, wkL hθ j U = 0) ∧
    ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → U x = 0}
  add_mem' {U V} hU hV := by
    refine ⟨fun θ hθ j => by rw [map_add, hU.1 θ hθ j, hV.1 θ hθ j, add_zero], ?_⟩
    filter_upwards [hU.2, hV.2, Lp.coeFn_add U V] with x h1 h2 h3 hx
    rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
  zero_mem' := ⟨fun θ hθ j => map_zero _, by
    filter_upwards [Lp.coeFn_zero EV 2 (volume : Measure E3)] with x hx _
    rw [hx]; rfl⟩
  smul_mem' c {U} hU := by
    refine ⟨fun θ hθ j => by rw [map_smul, hU.1 θ hθ j, smul_zero], ?_⟩
    filter_upwards [hU.2, Lp.coeFn_smul c U] with x h1 h2 hx
    rw [h2, Pi.smul_apply, h1 hx, smul_zero]

theorem isClosed_hSpace : IsClosed (hSpace : Set VS) := by
  have hset : (hSpace : Set VS) =
      (⋂ (θ : E3 → ℂ) (hθ : IsTest θ) (j : Fin 3), {U : VS | wkL hθ j U = 0}) ∩
        {U : VS | ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → U x = 0} := by
    ext U; simp [hSpace]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun θ => isClosed_iInter fun hθ => isClosed_iInter
    fun j => isClosed_eq (wkL hθ j).continuous continuous_const) isClosed_zero_off_ball

instance completeSpace_hSpace : CompleteSpace hSpace := isClosed_hSpace.completeSpace_coe

/-! ### `IsH10B` pairs and elements of `hSpace` -/

theorem ext_cpt {v v' : EV} (h : ∀ k, cptL k v = cptL k v') : v = v' :=
  sub_eq_zero.1 (eq_zero_of_cptL fun k => by rw [map_sub, h k, sub_self])

/-- The point value with one component `z` in slot `k`. -/
def embL (k : Fin 4) : ℂ →L[ℝ] EV :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => mkV (Pi.single k z)
      map_add' := fun z z' => ext_cpt fun i => by
        rw [map_add, cptL_mkV, cptL_mkV, cptL_mkV]
        by_cases hi : i = k
        · subst hi; simp
        · simp [Pi.single_apply, hi]
      map_smul' := fun c z => ext_cpt fun i => by
        rw [RingHom.id_apply, map_smul, cptL_mkV, cptL_mkV]
        by_cases hi : i = k
        · subst hi; simp
        · simp [Pi.single_apply, hi] }

theorem cptL_embL (i k : Fin 4) (z : ℂ) : cptL i (embL k z) = if i = k then z else 0 := by
  change cptL i (mkV (Pi.single k z)) = _
  rw [cptL_mkV, Pi.single_apply]

/-- The components `(w, G)` of a pair, as one family. -/
def pairFam (w : E3 → ℂ) (G : Fin 3 → E3 → ℂ) (k : Fin 4) (x : E3) : ℂ :=
  Fin.cons (α := fun _ => ℂ) (w x) (fun j => G j x) k

/-- The point value of a pair. -/
def pairVal (w : E3 → ℂ) (G : Fin 3 → E3 → ℂ) (x : E3) : EV :=
  ∑ k, embL k (pairFam w G k x)

theorem cptL_pairVal (w : E3 → ℂ) (G : Fin 3 → E3 → ℂ) (i : Fin 4) (x : E3) :
    cptL i (pairVal w G x) = pairFam w G i x := by
  simp [pairVal, map_sum, cptL_embL]

theorem memLp_pairVal {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hw : MemLp w 2 volume)
    (hG : ∀ j, MemLp (G j) 2 volume) : MemLp (pairVal w G) 2 volume := by
  have hk : ∀ k, MemLp (pairFam w G k) 2 volume := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hw
    · exact hG j
  have := memLp_finsetSum Finset.univ fun k _ => (embL k).comp_memLp' (hk k)
  convert this using 1
  funext x; simp [pairVal]

/-- **Every `IsH10B` pair is an element of `hSpace`.** -/
theorem exists_hSpace_of_isH10B {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH10B w G) :
    ∃ U : hSpace, (fun x => cptL 0 ((U : VS) x)) =ᵐ[volume] w ∧
      ∀ j, (fun x => cptL j.succ ((U : VS) x)) =ᵐ[volume] G j := by
  obtain ⟨hw, -, hG, hweak, h0⟩ := h
  have hG0 := fun j => gradient_zero_off_ball hw hG hweak h0 j
  have hm := memLp_pairVal hw hG
  set U : VS := hm.toLp _
  have hU := hm.coeFn_toLp
  have hc0 : (fun x => cptL 0 (U x)) =ᵐ[volume] w := by
    filter_upwards [hU] with x hx; rw [hx, cptL_pairVal]; rfl
  have hcj : ∀ j, (fun x => cptL j.succ (U x)) =ᵐ[volume] G j := fun j => by
    filter_upwards [hU] with x hx; rw [hx, cptL_pairVal]; simp [pairFam]
  refine ⟨⟨U, fun θ hθ j => ?_, ?_⟩, hc0, hcj⟩
  · change (∫ x, cptL 0 (U x) * pd j θ x) + ∫ x, cptL j.succ (U x) * θ x = 0
    have e1 : ∫ x, cptL 0 (U x) * pd j θ x = ∫ x, w x * pd j θ x :=
      integral_congr_ae (by filter_upwards [hc0] with x hx; rw [← hx])
    have e2 : ∫ x, cptL j.succ (U x) * θ x = ∫ x, G j x * θ x :=
      integral_congr_ae (by filter_upwards [hcj j] with x hx; rw [← hx])
    rw [e1, e2, hweak θ hθ j, neg_add_cancel]
  · filter_upwards [hU, h0, ae_all_iff.2 hG0] with x hx h1 h2 hxB
    rw [hx]
    refine eq_zero_of_cptL fun i => ?_
    rw [cptL_pairVal]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h1 hxB
    · simp [pairFam, h2 j hxB]

/-- The function component `w` of an element. -/
def wOf (U : hSpace) (x : E3) : ℂ := cptL 0 ((U : VS) x)

/-- The gradient components `Gⱼ` of an element. -/
def GOf (U : hSpace) (j : Fin 3) (x : E3) : ℂ := cptL j.succ ((U : VS) x)

theorem memLp_wOf (U : hSpace) : MemLp (wOf U) 2 volume := memLp_cpt U 0

theorem memLp_GOf (U : hSpace) (j : Fin 3) : MemLp (GOf U j) 2 volume := memLp_cpt U j.succ

theorem weak_of_mem (U : hSpace) (θ : E3 → ℂ) (hθ : IsTest θ) (j : Fin 3) :
    ∫ x, wOf U x * pd j θ x = -∫ x, GOf U j x * θ x :=
  eq_neg_of_add_eq_zero_left (U.2.1 θ hθ j)

theorem zero_off_of_mem (U : hSpace) : ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → (U : VS) x = 0 :=
  U.2.2

/-- **Every element of `hSpace` is an `IsH10B` pair** (the `L⁶` bound from
`exists_eLpNorm_six_le_weak`). -/
theorem isH10B_of_mem (U : hSpace) : IsH10B (wOf U) (GOf U) := by
  obtain ⟨K, hK, h6⟩ := exists_eLpNorm_six_le_weak
  have hw0 : ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → wOf U x = 0 := by
    filter_upwards [zero_off_of_mem U] with x hx hxB
    simp [wOf, hx hxB]
  have hb := h6 (memLp_wOf U) (memLp_GOf U) (weak_of_mem U) hw0
  refine ⟨memLp_wOf U, hb.trans_lt ?_, memLp_GOf U, weak_of_mem U, hw0⟩
  exact ENNReal.mul_lt_top hK.lt_top (ENNReal.sum_lt_top.2 fun j _ =>
    (memLp_GOf U j).eLpNorm_lt_top)

/-! ### The norm -/

theorem integrable_sq_norm {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

theorem norm_sq_eq_integral (U : VS) : ‖U‖ ^ 2 = ∫ x, ‖U x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- `‖U‖² = ‖w‖₂² + Σⱼ ‖Gⱼ‖₂²` (as integrals). -/
theorem norm_sq_eq_sum (U : hSpace) :
    ‖U‖ ^ 2 = (∫ x, ‖wOf U x‖ ^ 2) + ∑ j, ∫ x, ‖GOf U j x‖ ^ 2 := by
  rw [show ‖U‖ = ‖(U : VS)‖ from rfl, norm_sq_eq_integral]
  simp_rw [norm_sq_eq_sum_cpt]
  rw [integral_finsetSum _ fun k _ => integrable_sq_norm (memLp_cpt U k), Fin.sum_univ_succ]
  rfl

end MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
