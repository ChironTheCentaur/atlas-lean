/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDPiece3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsBad3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNormsR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D

/-!
# A2's export at radius `4/5` (rung A2-4, block and export)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is
A2's input to it, not the theorem.

* `habA2Frame_good`: on a good frame `(τ, U)` the amplitudes `a₁ = habAmp χ ψ N U P₁ r` and
  `a₂ = habAmp χ ψ N (−U) P₂.negA 0` satisfy every field of `HabA2Frame` at `Rb = 9/10`, with
  `S_A = (C_s (1+ρ)² (1+L))²`, `M = C_m (1+ρ)² (1+L)` and a constant phase bound `K`;
* `habA2RateInR_of_HQ`: the block statement `HabA2RateInR (4/5)` (frozen text,
  `a2/A2_RATE_R_FREEZE.lean`, amended to `Rb = 9/10`), from the **named input (f)** `HQStmtR`
  (verbatim `FreezeF.HQStmt`, `a2/d5c/f/F_HQ_FREEZE.lean`, proved by another thread). The bad set
  is the union of the (c2) `zBad`, (e) `nsBad`, (d) Chebyshev sets and the (f) set, with the
  second amplitude's sets pulled back along `U ↦ −U` (Haar measure is invariant).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA24Neg3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqAmp)
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D (MagIntCoeff)
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D (schwartzMul schwartzMul_apply)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D (pd)
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D (ampM)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem habZ_negRot_negA {N : ℝ} (hN : 0 < N) (ψ : E3 → ℂ) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (Rχ : ℝ) :
    habZ ψ N (negRot * U) P.negA Rχ = habZ ψ N U P Rχ := by
  have h : cauchyPhase (rotFrameZ (negRot * U)) (gsOne ψ N (negRot * U) P.negA) =
      fun x => -cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x := funext fun x => by
    have := habPhase_negRot_negA hN ψ U hA x
    rw [UnboundedMagneticA2AmpNorms3D.habPhase] at this
    rw [this, UnboundedMagneticAmpProd3D.cauchyPhase_neg]
  simp only [habZ, h, fderiv_fun_neg, norm_neg]

theorem slobNorm_negA' (σ : ℝ) (P : MagPot) (j : Fin 3) :
    slobNorm σ (fun x => (P.negA.A j x : ℂ)) = slobNorm σ (fun x => (P.A j x : ℂ)) := by
  simp only [MagPot.negA, Complex.ofReal_neg]
  unfold slobNorm
  congr 1
  · exact eLpNorm_neg _ 3 volume
  · congr 1
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [neg_sub_neg, eNorm_sub_rev]

theorem habV_negRot_mul (U : Rot) (x : E3) : habV (negRot * U) x = -habV U x := by
  simp only [habV, LinearIsometryEquiv.trans_apply, rotU_negRot_mul]

theorem habNsWt_habV_negRot (U : Rot) (σ : ℝ) :
    habNsWt (habV (negRot * U)) σ = habNsWt (habV U) σ := by
  funext ξ; simp only [habNsWt, habV_negRot_mul, inner_neg_left, neg_sq]

theorem habNs_habV_negRot (U : Rot) (σ : ℝ) :
    habNs (habV (negRot * U)) σ = habNs (habV U) σ := by
  funext h; simp only [habNs, habNsWt_habV_negRot]

theorem wtF_habV_negRot (U : Rot) (σ : ℝ) : wtF (habV (negRot * U)) σ = wtF (habV U) σ := by
  funext ξ; simp only [wtF, habV_negRot_mul, inner_neg_left, neg_sq]

theorem wMassF_habV_negRot (U : Rot) (σ : ℝ) :
    wMassF (habV (negRot * U)) σ = wMassF (habV U) σ := by
  funext h; simp only [wMassF, wtF_habV_negRot]

theorem habNsWt_mono (V : E3 ≃ₗᵢ[ℝ] E3) {σ σ' : ℝ} (h : σ ≤ σ') (ξ : E3) :
    habNsWt V σ ξ ≤ habNsWt V σ' ξ := by
  unfold habNsWt
  have h1 : ∀ a : ℝ, 1 ≤ 1 + a ^ 2 := fun a => by nlinarith [sq_nonneg a]
  have h2 : 1 ≤ 1 + inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ (V (ev 0)) ξ), sq_nonneg (inner ℝ (V (ev 1)) ξ)]
  have e1 : (-1 + 2 * σ) / 2 ≤ (-1 + 2 * σ') / 2 := by linarith
  refine add_le_add (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (h1 _) e1)
    (Real.rpow_le_rpow_of_exponent_le (h1 _) e1) (by positivity) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le h2 (by linarith))

theorem habNs_mono (V : E3 ≃ₗᵢ[ℝ] E3) {σ σ' : ℝ} (h : σ ≤ σ') (g : E3 → ℂ) :
    habNs V σ g ≤ habNs V σ' g := by
  exact lintegral_mono fun ξ => by gcongr; exact habNsWt_mono V h ξ

theorem memLp_of_supp {F : Type*} [NormedAddCommGroup F] {f : E3 → F} (hf : MemLp f 3 volume)
    {R : ℝ}
    (hs : ∀ᵐ x ∂volume, x ∉ closedBall (0 : E3) R → f x = 0) {p : ℝ≥0∞} (hp : p ≤ 3) :
    MemLp f p volume := by
  have he : f =ᵐ[volume] (closedBall (0 : E3) R).indicator f := by
    filter_upwards [hs] with x hx
    by_cases hm : x ∈ closedBall (0 : E3) R
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, hx hm]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E3) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  refine (memLp_congr_ae he).2 ?_
  rw [memLp_indicator_iff_restrict
    (measurableSet_closedBall (x := (0 : E3)) (ε := R)).nullMeasurableSet]
  exact (hf.restrict _).mono_exponent hp

open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D in
theorem magIntCoeff_of_classR {R ε₀ s t M : ℝ} {P : MagPot}
    (hP : UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P) : MagIntCoeff P := by
  obtain ⟨hA3, hAs, -, hg03, hg3, hg0s, hgs, -⟩ := hP
  have h1 : ∀ j, MemLp (P.A j) 1 volume := fun j => memLp_of_supp (hA3 j) (hAs j) (by norm_num)
  have h2 : ∀ j, MemLp (P.A j) 2 volume := fun j => memLp_of_supp (hA3 j) (hAs j) (by norm_num)
  refine ⟨fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
  · exact (memLp_one_iff_integrable.1 (h1 j)).ofReal
  · have e : (fun x => (P.A j x : ℂ) ^ 2) = fun x => ((P.A j x ^ 2 : ℝ) : ℂ) := by
      funext x; push_cast; ring
    rw [e]; exact ((h2 j).integrable_sq).ofReal
  · exact memLp_one_iff_integrable.1 (memLp_of_supp hg03 hg0s (by norm_num))
  · exact memLp_one_iff_integrable.1 (memLp_of_supp (hg3 j) (hgs j) (by norm_num))

open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D in
theorem magIntCoeff_negA {P : MagPot} (hP : MagIntCoeff P) : MagIntCoeff P.negA := by
  exact ⟨fun j => by simpa [MagPot.negA] using (hP.A j).neg,
    fun j => by simpa [MagPot.negA, neg_sq] using hP.A2 j, hP.g0, hP.g⟩

theorem schwartz_lipschitz (ψ : 𝓢(E3, ℂ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖ := by
  refine ⟨SchwartzMap.seminorm ℝ 0 1 ψ, apply_nonneg _ _, fun x y => ?_⟩
  have hd : ∀ z ∈ (Set.univ : Set E3), ‖fderiv ℝ (ψ : E3 → ℂ) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 ψ :=
    fun z _ => by
      have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ψ 1 z
      rwa [norm_iteratedFDeriv_one] at h
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (ψ.differentiableAt)) hd (mem_univ y) (mem_univ x)

/-- Every per-frame bound for one CGO amplitude `habAmp χ ψ (100T) V P r` on a good frame. -/
theorem amp_good {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) {σ : ℝ} (hσ : 0 < σ)
    (CQ : ℝ≥0∞) (hCQ : CQ ≠ ⊤) :
    ∃ Cs Cm : ℝ, 0 ≤ Cs ∧ 0 ≤ Cm ∧ ∀ P : MagPot, MagIntCoeff P → (∀ j, Measurable (P.A j)) →
      (∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, 1 ≤ T → ∀ τ ∈ Icc T (2 * T), ∀ (V : Rot) {ρ r L : ℝ}, 1 ≤ ρ → 0 ≤ r → r ≤ ρ →
      1 ≤ L → habZ ψ (100 * T) V P Rχ ≤ L →
      ∑ l, habNs (habV V) σ (pd l (gsOne ψ (100 * T) V P)) ≤ ENNReal.ofReal (L ^ 2) →
      (∀ l, wMassF (habV V) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ V) (gsOne ψ (100 * T) V P) x)) +
        wMassF (habV V) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ V) (gsOne ψ (100 * T) V P) x)) ≤ ENNReal.ofReal L) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame V) P (habAlow ψ T P) b (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame V) (1 / 2) w ^ (1 / 2 : ℝ)) →
      (∀ w : 𝓢(E3, ℂ), ‖srcA τ (rotHabFrame V) P (habAmp χ ψ (100 * T) V P r)
          (schwartzMul θ w)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((Cs * (1 + ρ) ^ 2 * (1 + L)) ^ 2) * habX τ (rotHabFrame V) (1 / 2) w) ∧
      HabAqAmp 1 (fun x => ψ' x * habAmp χ ψ (100 * T) V P r x) ∧
      (∀ x ∈ ball (0 : E3) (9 / 10),
        habAmp χ ψ (100 * T) V P r x = ψ' x * habAmp χ ψ (100 * T) V P r x) ∧
      ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) V P r x) ≤
        ENNReal.ofReal (Cm * (1 + ρ) ^ 2 * (1 + L)) ∧
      (eLpNorm (habAmp χ ψ (100 * T) V P r : E3 → ℂ) 2 μB).toReal ≤ Cm * (1 + ρ) ^ 2 * (1 + L) ∧
      (∀ j, (eLpNorm (fun x => pd j (habAmp χ ψ (100 * T) V P r) x) 2 μB).toReal ≤
        Cm * (1 + ρ) ^ 2 * (1 + L)) ∧
      (ampM (habAmp χ ψ (100 * T) V P r)).toReal ≤ (Cm * (1 + ρ) ^ 2 * (1 + L)) ^ 2 ∧
      (eLpNorm (habAmp χ ψ (100 * T) V P r : E3 → ℂ) 6 μB).toReal ≤
        Cm * (1 + ρ) ^ 2 * (1 + L) := by
  obtain ⟨Cθ, hCθ, HS⟩ := UnboundedMagneticA24SrcA3D.enorm_srcA_habAmp_le θ
  obtain ⟨Cn, hCn, HN⟩ := UnboundedMagneticA2AmpNormsR3D.habAmp_normsR hs hs1 ε₀ hχc hψc hψ'c
    hχ1 hχs hψ1 hψs hψ'1 hψ's
  obtain ⟨Kφ, hKφ, HΦ⟩ := UnboundedMagneticPhiSup3D.habPhiSup_zero hs hs1 ε₀ hψs
  obtain ⟨Ca, hCa, HA⟩ := UnboundedMagneticA2AmpNormsR3D.habAmp_ampNormR hs hs1 le_rfl ε₀ Kφ hKφ
    hχc hψc hψ'c hχ1 hχs hψ1 hψs hψ's
  obtain ⟨Lψ, hLψ, hψL⟩ := schwartz_lipschitz ψ
  have hRχ : 1 ≤ Rχ := by
    have := UnboundedMagneticA2AmpNorms3D.two_le_of_cut hχ1 hχs; linarith
  set σ₀ := min σ (1 / 6) with hσ₀_def
  have hσ₀ : 0 < σ₀ := lt_min hσ (by norm_num)
  have hσ₀4 : σ₀ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Kl, hKl, HL⟩ := UnboundedMagneticA24Good3D.enorm_lapS_good_le hs hs1 hσ₀ hσ₀4
    (hσ₀4.trans (by norm_num)) hLψ θ hε₀ hχc hψc hψ1 hψL hψs hRχ hχs
  obtain ⟨C4, hC4, H4⟩ := UnboundedMagneticEmbedLp3D.eLpNorm_le_slobNorm_of_lt (p := 4) (s := s)
    (by linarith) hs1 (by norm_num) (by linarith)
  set CA : ℝ≥0∞ := 1 * (3 * (C4 * ENNReal.ofReal ε₀) ^ 2) + 2 * (3 * (C4 * ENNReal.ofReal ε₀))
    with hCA_def
  have hCA : CA ≠ ⊤ := by
    have : C4 * ENNReal.ofReal ε₀ ≠ ⊤ := ENNReal.mul_ne_top hC4 ENNReal.ofReal_ne_top
    rw [hCA_def]; finiteness
  set t := (CA * ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) + CQ).toReal with ht_def
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  refine ⟨t * Ca + Kl.toReal, Cn + Ca, by positivity, by positivity, ?_⟩
  intro P hP hm hA0 hsl T hT τ hτ V ρ r L hρ hr0 hrρ hL hZ hNs hD hQ
  have hτ1 : 1 ≤ τ := hT.trans hτ.1
  have hN : (1 : ℝ) ≤ 100 * T := by linarith
  have hτN : 100 * T / 200 ≤ τ := by linarith [hτ.1]
  have hsl1 : ∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ := fun j =>
    (Finset.single_le_sum (f := fun j => slobNorm s (fun x => (P.A j x : ℂ)))
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans hsl
  have hslt : ∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsl1 j)
  have hD₀ : ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ ε₀ := by
    rw [← ENNReal.toReal_sum fun j _ => hslt j]
    exact ENNReal.toReal_le_of_le_ofReal hε₀ hsl
  have habs : |r| ≤ ρ := by rw [abs_of_nonneg hr0]; exact hrρ
  obtain ⟨h2, h6, hpd, hM, hAq, heq⟩ := HN P hP.A hm hslt hD₀ V (100 * T) hN ρ r habs
  have hAN := HA P hP.A hm hslt hD₀ (HΦ P hP.A hm hslt hD₀) V (100 * T) hN τ hτN ρ r habs
  set Z := habZ ψ (100 * T) V P Rχ with hZ_def
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hρ2 : 1 + ρ ≤ (1 + ρ) ^ 2 := by nlinarith
  set G := (1 + ρ) ^ 2 * (1 + L) with hG_def
  have hG1 : 1 ≤ G := by rw [hG_def]; nlinarith
  have hCnG : Cn ≤ (Cn + Ca) * (1 + ρ) ^ 2 * (1 + L) := by
    rw [mul_assoc]; nlinarith
  have hAG : Ca * (1 + ρ) ^ 2 * (1 + Z) ≤ (Cn + Ca) * (1 + ρ) ^ 2 * (1 + L) := by
    gcongr
    · linarith
  have hNG : Cn * (1 + ρ) ^ 2 * (1 + Z) ≤ (Cn + Ca) * (1 + ρ) ^ 2 * (1 + L) := by
    gcongr
    · linarith
  refine ⟨fun w => ?_, hAq, heq, hAN.trans (ENNReal.ofReal_le_ofReal hAG), h2.trans hCnG,
    fun j => (hpd j).trans (le_trans (by gcongr) hNG), hM.trans (by gcongr), h6.trans hCnG⟩
  -- the source bound
  set a := habAmp χ ψ (100 * T) V P r with ha_def
  set X := habX τ (rotHabFrame V) (1 / 2) w with hX_def
  set Y := X ^ (1 / 2 : ℝ) with hY_def
  have hS := HS hχc hψc hψr hψ1 (R' := 9 / 10) hθ0 hχθ hψ0 hψ'1 hP
    (fun j x hx => hA0 j x (by linarith)) hτ1 (by linarith : (0 : ℝ) < T) V r w
  have hb : (⇑(schwartzMul ψ' a) : E3 → ℂ) = fun x => ψ' x * a x :=
    funext fun x => schwartzMul_apply ψ' a x
  have hQ' := hQ a (schwartzMul ψ' a) (by rw [hb]; exact hAq)
    (fun x hx => by rw [schwartzMul_apply]; exact heq x hx) w
  rw [hb] at hQ'
  have hNs' : ∑ l, habNs (habV V) σ₀ (pd l (gsOne ψ (100 * T) V P)) ≤ ENNReal.ofReal (L ^ 2) :=
    (Finset.sum_le_sum fun l _ => habNs_mono _ (min_le_left _ _) _).trans hNs
  have hLp := HL P hP.A hm hsl V (100 * T) hN τ hτ1 hr0 hrρ (by linarith) hZ hNs' hD
    (fun l => UnboundedMagneticDJKer3D.djKer_holds ψ χ hψs hχc (1 / 4) (100 * T) hN P hP.A V r hr0
      l) w
  have hYc : (ENNReal.ofReal Cθ * X) ^ (1 / 2 : ℝ) = ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) * Y :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have h4 : ∀ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ≤ C4 * ENNReal.ofReal ε₀ := fun j => by
    have h := H4 _ (Complex.measurable_ofReal.comp (hm j))
    rw [show ENNReal.ofReal 4 = 4 by norm_num] at h
    exact h.trans (by gcongr; exact hsl1 j)
  have hτi : (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 :=
    ENNReal.rpow_le_one (ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 hτ1)) (by norm_num)
  have hS2 : ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2 ≤
      3 * (C4 * ENNReal.ofReal ε₀) ^ 2 := by
    calc _ ≤ ∑ _j : Fin 3, (C4 * ENNReal.ofReal ε₀) ^ 2 := Finset.sum_le_sum fun j _ => by
            gcongr; exact h4 j
      _ = _ := by simp [Finset.sum_const]
  have hS1 : ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ≤ 3 * (C4 * ENNReal.ofReal ε₀) := by
    calc _ ≤ ∑ _j : Fin 3, C4 * ENNReal.ofReal ε₀ := Finset.sum_le_sum fun j _ => h4 j
      _ = _ := by simp [Finset.sum_const]
  have hAt : (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
      (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
      2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ≤ CA := by
    rw [hCA_def]; gcongr
  have hAb : ampNorm τ (fun x => ψ' x * a x) ≤ ENNReal.ofReal (Ca * G) :=
    hAN.trans (ENNReal.ofReal_le_ofReal (by rw [hG_def, ← mul_assoc]; gcongr))
  have hLG : Kl * ENNReal.ofReal ((1 + ρ) * (1 + L)) ≤ Kl * ENNReal.ofReal G := by
    have : (1 + ρ) * (1 + L) ≤ G := by
      rw [hG_def]; exact mul_le_mul_of_nonneg_right hρ2 (by linarith)
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal this)
  have key : ‖srcA τ (rotHabFrame V) P a (schwartzMul θ w)‖ₑ ≤
      ENNReal.ofReal ((t * Ca + Kl.toReal) * G) * Y := by
    have hB : (CA * ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) + CQ) * ENNReal.ofReal (Ca * G) +
        Kl * ENNReal.ofReal G = ENNReal.ofReal ((t * Ca + Kl.toReal) * G) := by
      have h1 : CA * ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) + CQ = ENNReal.ofReal t := by
        rw [ht_def, ENNReal.ofReal_toReal]
        exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCA
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), hCQ⟩
      rw [h1, ← ENNReal.ofReal_toReal hKl, ← ENNReal.ofReal_mul ht,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
      congr 1; rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring
    rw [← hB]
    calc _ ≤ _ := hS
      _ = ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
              (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
            2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
            ampNorm τ (fun x => ψ' x * a x) * (ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) * Y) +
          (‖srcQ (gradDatum P) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame V) P (habAlow ψ T P) (schwartzMul ψ' a)
              (schwartzMul θ w) x‖ₑ) +
          ‖∫ x, conj (lapS a x) * schwartzMul θ w x‖ₑ := by
            rw [hYc, add_assoc (_ * _ * _)]
      _ ≤ CA * ENNReal.ofReal (Ca * G) * (ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) * Y) +
          CQ * ENNReal.ofReal (Ca * G) * Y + Kl * ENNReal.ofReal G * Y := by
            gcongr
            · exact hQ'.trans (by gcongr)
            · exact hLp.trans (by gcongr)
      _ = _ := by ring
  calc ‖srcA τ (rotHabFrame V) P a (schwartzMul θ w)‖ₑ ^ 2
      ≤ (ENNReal.ofReal ((t * Ca + Kl.toReal) * G) * Y) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), hY_def, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num [hG_def, mul_assoc]

/-- **Per-frame assembly of `HabA2Frame`** on a good frame: `a₁ = habAmp χ ψ N U P₁ r`,
`a₂ = habAmp χ ψ N (−U) P₂.negA 0`. -/
theorem habA2Frame_good {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) {σ : ℝ} (hσ : 0 < σ)
    (CQ : ℝ≥0∞) (hCQ : CQ ≠ ⊤) :
    ∃ Cs Cm Kc : ℝ, 0 ≤ Cs ∧ 0 ≤ Cm ∧ 0 ≤ Kc ∧ ∀ P₁ P₂ : MagPot, MagIntCoeff P₁ →
      (∀ j, Measurable (P₁.A j)) → (∀ j (x : E3), 4 / 5 < ‖x‖ → P₁.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P₁.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ → MagIntCoeff P₂ →
      (∀ j, Measurable (P₂.A j)) → (∀ j (x : E3), 4 / 5 < ‖x‖ → P₂.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P₂.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, 1 ≤ T → ∀ τ ∈ Icc T (2 * T), ∀ (U : Rot) {ρ r L : ℝ}, 1 ≤ ρ → r ∈ Ioc 0 ρ →
      1 ≤ L → habZ ψ (100 * T) U P₁ Rχ ≤ L → habZ ψ (100 * T) U P₂ Rχ ≤ L →
      (∀ i : Fin 2, ∑ l, habNs (habV U) σ (pd l (gsOne ψ (100 * T) U (![P₁, P₂] i))) ≤
        ENNReal.ofReal (L ^ 2)) →
      (∀ l, wMassF (habV U) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ (100 * T) U P₁) x)) +
        wMassF (habV U) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ U) (gsOne ψ (100 * T) U P₁) x)) ≤ ENNReal.ofReal L) →
      (∀ l, wMassF (habV (negRot * U)) (1 / 4) (pd l fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ (negRot * U)) (gsOne ψ (100 * T) (negRot * U) P₂.negA) x)) +
        wMassF (habV (negRot * U)) (1 / 4) (fun x => χ x * Complex.exp (-Complex.I *
          cauchyPhase (rotFrameZ (negRot * U)) (gsOne ψ (100 * T) (negRot * U) P₂.negA) x)) ≤
          ENNReal.ofReal L) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P₁) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame U) P₁ (habAlow ψ T P₁) b (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)) →
      (∀ a b : 𝓢(E3, ℂ), HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
        ∀ w : 𝓢(E3, ℂ),
          ‖srcQ (gradDatum P₂.negA) a (schwartzMul θ w)‖ₑ +
            ‖∫ x, srcHighI τ (rotHabFrame (negRot * U)) P₂.negA (habAlow ψ T P₂.negA) b
              (schwartzMul θ w) x‖ₑ ≤
            CQ * ampNorm τ b * habX τ (rotHabFrame (negRot * U)) (1 / 2) w ^ (1 / 2 : ℝ)) →
      UnboundedMagneticA1Final3D.HabA2Frame P₁ P₂ θ ψ (100 * T) τ U r
        ((Cs * (1 + ρ) ^ 2 * (1 + L)) ^ 2) (Cm * (1 + ρ) ^ 2 * (1 + L)) Kc (9 / 10) := by
  obtain ⟨Cs, Cm, hCs, hCm, H⟩ := amp_good hs hs1 hε₀ θ hχc hχ1 hχs hθ0 hχθ hψc hψr hψ1 hψs hψ0
    hψ'c hψ'1 hψ's hσ CQ hCQ
  obtain ⟨Cg, hCg, HK⟩ := UnboundedMagneticPhaseGs3D.norm_exp_cauchyPhase_gs_le hs hs1
  refine ⟨Cs, Cm, Real.exp (Cg * (2 * ε₀)), hCs, hCm, (Real.exp_pos _).le, ?_⟩
  intro P₁ P₂ hP₁ hm₁ hA₁ hsl₁ hP₂ hm₂ hA₂ hsl₂ T hT τ hτ U ρ r L hρ hr hL hZ₁ hZ₂ hNs hD₁ hD₂
    hQ₁ hQ₂
  have hN0 : (0 : ℝ) < 100 * T := by linarith
  have hP₂n := magIntCoeff_negA hP₂
  have hm₂n : ∀ j, Measurable (P₂.negA.A j) := fun j => (hm₂ j).neg
  have hA₂n : ∀ j (x : E3), 4 / 5 < ‖x‖ → P₂.negA.A j x = 0 := fun j x hx => by
    simp [MagPot.negA, hA₂ j x hx]
  have hsl₂n : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ := by
    simpa only [slobNorm_negA'] using hsl₂
  have hZ₂n : habZ ψ (100 * T) (negRot * U) P₂.negA Rχ ≤ L := by
    rw [habZ_negRot_negA hN0 ψ U hP₂.A]; exact hZ₂
  have hgs : gsOne ψ (100 * T) (negRot * U) P₂.negA = gsOne ψ (100 * T) U P₂ :=
    funext (gsOne_negRot_negA hN0 ψ U hP₂.A)
  have hNs₂n : ∑ l, habNs (habV (negRot * U)) σ (pd l (gsOne ψ (100 * T) (negRot * U) P₂.negA)) ≤
      ENNReal.ofReal (L ^ 2) := by
    rw [habNs_habV_negRot, hgs]; exact hNs 1
  obtain ⟨S₁, hb₁, he₁, hn₁, hL₁, hd₁, hM₁, h6₁⟩ := H P₁ hP₁ hm₁ hA₁ hsl₁ T hT τ hτ U hρ hr.1.le
    hr.2 hL hZ₁ (hNs 0) hD₁ hQ₁
  obtain ⟨S₂, hb₂, he₂, hn₂, hL₂, hd₂, hM₂, h6₂⟩ := H P₂.negA hP₂n hm₂n hA₂n hsl₂n T hT τ hτ
    (negRot * U) hρ le_rfl (by linarith) hL hZ₂n hNs₂n hD₂ hQ₂
  have hψ0' : ∀ x : E3, 1 < ‖x‖ → ψ x = 0 := fun x hx => hψ0 x (by linarith)
  have hslt : ∀ (P : MagPot), ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≠ ⊤ := fun P h j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => slobNorm s (fun x => (P.A j x : ℂ)))
        (fun _ _ => bot_le) (Finset.mem_univ j)).trans h)
  have hsum : ∀ (P : MagPot), ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ ε₀ := fun P h => by
    rw [← ENNReal.toReal_sum fun j _ => hslt P h j]
    exact ENNReal.toReal_le_of_le_ofReal hε₀ h
  refine ⟨habAmp χ ψ (100 * T) U P₁ r, habAmp χ ψ (100 * T) (negRot * U) P₂.negA 0, _, _,
    S₁, fun w => ?_, hb₁, hb₂, he₁, he₂, hn₁, hn₂, hL₁, hL₂, hd₁, hd₂, hM₁, hM₂, h6₁, h6₂,
    (contDiff_gsOne (ψ.smooth ⊤) hN0 U hP₁.A).sub (contDiff_gsOne (ψ.smooth ⊤) hN0 U hP₂.A),
    (hasCompactSupport_gsOne hψc _ U P₁).sub (hasCompactSupport_gsOne hψc _ U P₂),
    fun x => ?_, fun x hx => ?_⟩
  · have h := S₂ w
    rw [rotHabFrame_negRot_mul] at h
    exact h
  · have h := HK ψ ψ.continuous.measurable hψ1 hψ0' U (100 * T) (by linarith) P₁ P₂ hP₁.A hP₂.A
      hm₁ hm₂ (hslt P₁ hsl₁) (hslt P₂ hsl₂) x
    rw [← neg_mul] at h
    refine h.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hCg))
    rw [Finset.sum_add_distrib]
    linarith [hsum P₁ hsl₁, hsum P₂ hsl₂]
  · exact habAmp_prod_eq hχc hψc hψ0' hN0 U hP₁.A hP₂.A r
      (hχ1 x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)))

/-- Chebyshev for a squared frame average. -/
theorem rotRho_lt_le {f : Rot → ℝ≥0∞} (hf : Measurable f) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (h : ∫⁻ U, f U ^ 2 ∂rotRho ≤ ENNReal.ofReal C) :
    rotRho {U | ENNReal.ofReal L < f U} ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) := by
  have key := mul_meas_ge_le_lintegral₀ (μ := rotRho) (hf.pow_const 2).aemeasurable
    (ENNReal.ofReal L ^ 2)
  have hsub : {U | ENNReal.ofReal L < f U} ⊆ {U | ENNReal.ofReal L ^ 2 ≤ f U ^ 2} :=
    fun U (hU : ENNReal.ofReal L < f U) => show ENNReal.ofReal L ^ 2 ≤ f U ^ 2 from
      pow_le_pow_left₀ zero_le (le_of_lt hU) 2
  have hL2 : ENNReal.ofReal L ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hL).ne'
  have hL2t : ENNReal.ofReal L ^ 2 ≠ ⊤ := by finiteness
  calc rotRho {U | ENNReal.ofReal L < f U} ≤ rotRho {U | ENNReal.ofReal L ^ 2 ≤ f U ^ 2} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal L ^ 2 := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hL2) (Or.inl hL2t), mul_comm]
        exact key.trans h
    _ = _ := by
        rw [Real.rpow_neg hL.le, Real.rpow_two, ENNReal.ofReal_mul hC,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hL.le, div_eq_mul_inv]

/-- The named input (f), verbatim `FreezeF.HQStmt` (`a2/d5c/f/F_HQ_FREEZE.lean`). -/
def HQStmtR (s ε₀ : ℝ) (θ ψ : 𝓢(E3, ℂ)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ P : MagPot, UnboundedMagneticBilin3D.MagIntCoeff P → (∀ j, Measurable (P.A j)) →
      (∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, T₀ ≤ T →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c))) ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ a b : 𝓢(E3, ℂ),
          HabermanAvgAqGood3D.HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
          ∀ w : 𝓢(E3, ℂ),
            ‖srcQ (UnboundedMagneticSrcSplit3D.gradDatum P) a
                (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ +
              ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P) b
                (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ ≤
              C * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)

/-- `RepFacts` with `A` supported in the `R`-ball, verbatim `FreezeA2R.RepFactsR`. -/
def RepFactsR (R : ℝ) (P : MagPot) : Prop :=
  (∀ j, Measurable (P.A j)) ∧ (∀ j x, R < ‖x‖ → P.A j x = 0) ∧
    (∀ x, 3 / 4 < ‖x‖ → P.g0 x = 0) ∧ ∀ j x, 3 / 4 < ‖x‖ → P.g j x = 0

open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D (HabMagClassR) in
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Block3D (HabA2Block) in
open MathlibExt.Analysis.Scattering.UnboundedMagneticDJKer3D (ampE) in
/-- **A2's export at radius `4/5`** (`HabA2RateInR (4/5)`, block at `Rb = 9/10`), from the named
input (f) `HQStmtR`. -/
theorem habA2RateInR_of_HQ {s t ε₀ M : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hε₀ : 0 ≤ ε₀)
    (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1) (hHQ : HQStmtR s ε₀ θ ψ) :
    ∃ C cA T₀ : ℝ, ∃ n : ℕ, 0 ≤ C ∧ 0 < cA ∧ 1 ≤ T₀ ∧
      ∀ P₁ P₂ : MagPot, HabMagClassR (4 / 5) ε₀ s t M P₁ → HabMagClassR (4 / 5) ε₀ s t M P₂ →
        RepFactsR (4 / 5) P₁ → RepFactsR (4 / 5) P₂ → ∀ T : ℝ, T₀ ≤ T → ∀ ρ L : ℝ, 1 ≤ ρ →
        ρ ≤ T → 1 ≤ L →
          ∃ (SA M' K : ℝ) (mA : ℝ≥0∞), 0 ≤ SA ∧ 0 ≤ M' ∧ 0 ≤ K ∧
            SA + M' + K ≤ C * (1 + ρ) ^ n * (1 + L) ^ n ∧ mA ≠ ⊤ ∧
            mA.toReal ≤ C * (T ^ (-cA) + L ^ (-(2 : ℝ))) ∧
            HabA2Block P₁ P₂ θ ψ (100 * T) T ρ SA M' K (9 / 10) mA := by
  obtain ⟨CQ, hCQ, cq, hcq, TQ, hTQ, HQ⟩ := hHQ
  obtain ⟨σ, Cns, hσ, hCns, HNs⟩ :=
    nsBad_le_R (4 / 5) ε₀ s t M (by linarith) hs1 ψ hψ1 hψs
  have hRχ : 1 ≤ Rχ := by
    have := UnboundedMagneticA2AmpNorms3D.two_le_of_cut hχ1 hχs; linarith
  obtain ⟨Cz, hCz, HZ⟩ := habZ_avg_le_R (4 / 5) ε₀ s t M (by linarith) hs1 ψ hψ1 hψs hRχ
  obtain ⟨Cd, hCd, HD⟩ := UnboundedMagneticDPiece3D.dAvg_holds (4 / 5) ε₀ s t M hs hs1 ψ hψ1 hψs χ
    hχc (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Cs, Cm, Kc, hCs, hCm, hKc, HF⟩ := habA2Frame_good hs hs1 hε₀ θ hχc hχ1 hχs hθ0 hχθ hψc
    hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's hσ CQ hCQ
  refine ⟨Cs ^ 2 + Cm + Kc + Cz + Cns + 6 * Cd + 2 * CQ.toReal, cq, TQ, 4, by positivity, hcq, hTQ,
    ?_⟩
  intro P₁ P₂ hc₁ hc₂ hr₁ hr₂ T hT ρ L hρ hρT hL
  obtain ⟨hm₁, hs₁, -, -⟩ := hr₁
  obtain ⟨hm₂, hs₂, -, -⟩ := hr₂
  have hT1 : 1 ≤ T := hTQ.trans hT
  have hN : (1 : ℝ) ≤ 100 * T := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hI₁ := magIntCoeff_of_classR hc₁
  have hI₂ := magIntCoeff_of_classR hc₂
  have hsl₁ := hc₁.2.2.1
  have hsl₂ := hc₂.2.2.1
  have hcb : ∀ P : MagPot, (∀ j x, (4 / 5 : ℝ) < ‖x‖ → P.A j x = 0) →
      ∀ j x, x ∉ closedBall (0 : E3) (4 / 5) → P.A j x = 0 := fun P h j x hx =>
    h j x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx)
  have hmn : ∀ j, Measurable (P₂.negA.A j) := fun j => (hm₂ j).neg
  have hsn : ∀ j (x : E3), 4 / 5 < ‖x‖ → P₂.negA.A j x = 0 := fun j x hx => by
    simp [MagPot.negA, hs₂ j x hx]
  have hsln : ∑ j, slobNorm s (fun x => (P₂.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ := by
    simpa only [slobNorm_negA'] using hsl₂
  have hA3n : ∀ j, MemLp (P₂.negA.A j) 3 volume := fun j => (hc₂.1 j).neg
  -- the bad frames
  obtain ⟨-, hZB⟩ := HZ P₁ P₂ hc₁ hc₂ hm₁ hs₁ hm₂ hs₂ (100 * T) hN
  obtain ⟨hZm, hZμ⟩ := hZB L hL0
  obtain ⟨hNm, hNμ, hNg⟩ := HNs P₁ P₂ hc₁ hc₂ hm₁ hs₁ hm₂ hs₂ (100 * T) hN L hL0
  have HD₁ := fun l => HD P₁ hc₁.1 hm₁ (hcb P₁ hs₁) hsl₁ (100 * T) hN l
  have HD₂ := fun l => HD P₂.negA hA3n hmn (hcb P₂.negA hsn) hsln (100 * T) hN l
  set F₁ : Fin 3 → Rot → ℝ≥0∞ := fun l U =>
    wMassF (habV U) (1 / 4) (pd l fun x => χ x * ampE ψ (100 * T) U P₁ x) +
      wMassF (habV U) (1 / 4) (fun x => χ x * ampE ψ (100 * T) U P₁ x) with hF₁
  set F₂ : Fin 3 → Rot → ℝ≥0∞ := fun l U =>
    wMassF (habV U) (1 / 4) (pd l fun x => χ x * ampE ψ (100 * T) U P₂.negA x) +
      wMassF (habV U) (1 / 4) (fun x => χ x * ampE ψ (100 * T) U P₂.negA x) with hF₂
  set D₁ : Set Rot := ⋃ l, {U | ENNReal.ofReal L < F₁ l U} with hD₁_def
  set D₂' : Set Rot := ⋃ l, {U | ENNReal.ofReal L < F₂ l U} with hD₂'_def
  set D₂ : Set Rot := (fun U => negRot * U) ⁻¹' D₂' with hD₂_def
  have hD₁m : MeasurableSet D₁ :=
    MeasurableSet.iUnion fun l => measurableSet_lt measurable_const (HD₁ l).1
  have hD₂'m : MeasurableSet D₂' :=
    MeasurableSet.iUnion fun l => measurableSet_lt measurable_const (HD₂ l).1
  have hD₂m : MeasurableSet D₂ := measurePreserving_negRot_mul.measurable hD₂'m
  have hD₁μ : rotRho D₁ ≤ 3 * ENNReal.ofReal (Cd * L ^ (-(2 : ℝ))) :=
    (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      rotRho_lt_le (HD₁ l).1 hCd hL0 (HD₁ l).2).trans (by simp))
  have hD₂μ : rotRho D₂ ≤ 3 * ENNReal.ofReal (Cd * L ^ (-(2 : ℝ))) := by
    rw [hD₂_def, measurePreserving_negRot_mul.measure_preimage hD₂'m.nullMeasurableSet]
    exact (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun l _ =>
      rotRho_lt_le (HD₂ l).1 hCd hL0 (HD₂ l).2).trans (by simp))
  set S : Set Rot := zBad ψ (100 * T) Rχ L P₁ P₂ ∪ nsBad ψ σ (100 * T) L P₁ P₂ ∪ D₁ ∪ D₂
    with hS_def
  have hSm : MeasurableSet S := ((hZm.union hNm).union hD₁m).union hD₂m
  set y := L ^ (-(2 : ℝ)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hx0 : 0 ≤ T ^ (-cq) := by positivity
  have hSμ : rotRho S ≤ ENNReal.ofReal ((Cz + Cns + 6 * Cd) * y) := by
    have e : (Cz + Cns + 6 * Cd) * y = Cz * y + Cns * y + 3 * (Cd * y) + 3 * (Cd * y) := by ring
    have h1 : 0 ≤ Cz * y := mul_nonneg hCz hy0
    have h2 : 0 ≤ Cns * y := mul_nonneg hCns hy0
    have h3 : 0 ≤ 3 * (Cd * y) := by have := mul_nonneg hCd hy0; positivity
    rw [e, ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add (by positivity) h3,
      ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (p := (3 : ℝ)) (by norm_num),
      ENNReal.ofReal_ofNat]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hZμ hNμ)) hD₁μ)) hD₂μ)
  -- the q-part bad sets
  obtain ⟨B₁, hB₁m, hB₁μ, HB₁⟩ := HQ P₁ hI₁ hm₁ hs₁ hsl₁ T hT
  obtain ⟨B₂, hB₂m, hB₂μ, HB₂⟩ := HQ P₂.negA (magIntCoeff_negA hI₂) hmn hsn hsln T hT
  set μT := (volume.restrict (Icc T (2 * T))).prod rotRho with hμT
  have hΦ : MeasurePreserving (Prod.map id fun U => negRot * U) μT μT :=
    (MeasurePreserving.id _).prod measurePreserving_negRot_mul
  set Bad : Set (ℝ × Rot) := (univ ×ˢ S) ∪ B₁ ∪ (Prod.map id fun U => negRot * U) ⁻¹' B₂
    with hBad
  set a := 1 + ρ
  set b := 1 + L
  have ha : 1 ≤ a := by linarith
  have hb : 1 ≤ b := by linarith
  refine ⟨(Cs * a ^ 2 * b) ^ 2, Cm * a ^ 2 * b, Kc,
    ENNReal.ofReal ((Cz + Cns + 6 * Cd) * y + 2 * CQ.toReal * T ^ (-cq)), by positivity,
    by positivity, hKc, ?_, ENNReal.ofReal_ne_top, ?_, Bad, ?_, ?_, ?_⟩
  · have h1 : a ^ 4 * b ^ 2 ≤ a ^ 4 * b ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by norm_num)) (by positivity)
    have h2 : a ^ 2 * b ≤ a ^ 4 * b ^ 4 := by
      have hb4 : b ≤ b ^ 4 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ 4 by norm_num)
      exact mul_le_mul (pow_le_pow_right₀ ha (by norm_num)) hb4 (by positivity) (by positivity)
    have h3 : 1 ≤ a ^ 4 * b ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)
    have hr : 0 ≤ (Cz + Cns + 6 * Cd + 2 * CQ.toReal) * (a ^ 4 * b ^ 4) := by positivity
    have e1 : (Cs * a ^ 2 * b) ^ 2 = Cs ^ 2 * (a ^ 4 * b ^ 2) := by ring
    have e3 : Cm * a ^ 2 * b = Cm * (a ^ 2 * b) := by ring
    have e2 : (Cs ^ 2 + Cm + Kc + Cz + Cns + 6 * Cd + 2 * CQ.toReal) * a ^ 4 * b ^ 4 =
        Cs ^ 2 * (a ^ 4 * b ^ 4) + Cm * (a ^ 4 * b ^ 4) + Kc * (a ^ 4 * b ^ 4) +
          (Cz + Cns + 6 * Cd + 2 * CQ.toReal) * (a ^ 4 * b ^ 4) := by ring
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Cs)
    have := mul_le_mul_of_nonneg_left h2 hCm
    have := mul_le_mul_of_nonneg_left h3 hKc
    linarith
  · rw [ENNReal.toReal_ofReal (by positivity)]
    have h1 : (Cz + Cns + 6 * Cd) * y ≤
        (Cs ^ 2 + Cm + Kc + Cz + Cns + 6 * Cd + 2 * CQ.toReal) * y :=
      mul_le_mul_of_nonneg_right (by nlinarith [ENNReal.toReal_nonneg (a := CQ)]) hy0
    have h2 : 2 * CQ.toReal * T ^ (-cq) ≤
        (Cs ^ 2 + Cm + Kc + Cz + Cns + 6 * Cd + 2 * CQ.toReal) * T ^ (-cq) :=
      mul_le_mul_of_nonneg_right (by nlinarith [ENNReal.toReal_nonneg (a := CQ)]) hx0
    rw [mul_add]; linarith
  · exact ((MeasurableSet.univ.prod hSm).union hB₁m).union (hΦ.measurable hB₂m)
  · have hprod : μT (univ ×ˢ S) = ENNReal.ofReal T * rotRho S := by
      rw [hμT, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
      congr 2; ring
    calc μT Bad ≤ μT (univ ×ˢ S) + μT B₁ + μT ((Prod.map id fun U => negRot * U) ⁻¹' B₂) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal T * ENNReal.ofReal ((Cz + Cns + 6 * Cd) * y) +
            ENNReal.ofReal T * (CQ * ENNReal.ofReal (T ^ (-cq))) +
            ENNReal.ofReal T * (CQ * ENNReal.ofReal (T ^ (-cq))) := by
          rw [hΦ.measure_preimage hB₂m.nullMeasurableSet, hprod]
          gcongr
      _ = _ := by
          have hA0 : 0 ≤ (Cz + Cns + 6 * Cd) * y := mul_nonneg (by linarith) hy0
          have hmA : ENNReal.ofReal ((Cz + Cns + 6 * Cd) * y + 2 * CQ.toReal * T ^ (-cq)) =
              ENNReal.ofReal ((Cz + Cns + 6 * Cd) * y) +
                (CQ * ENNReal.ofReal (T ^ (-cq)) + CQ * ENNReal.ofReal (T ^ (-cq))) := by
            rw [ENNReal.ofReal_add hA0 (by positivity), mul_assoc,
              ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
              ENNReal.ofReal_mul (p := CQ.toReal) ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hCQ, ENNReal.ofReal_ofNat, two_mul]
          rw [hmA, mul_add, mul_add, add_assoc]
  · intro τ hτ U hU r hr
    have hUS : U ∉ S := fun h => hU (Or.inl (Or.inl ⟨mem_univ _, h⟩))
    have hB1 : (τ, U) ∉ B₁ := fun h => hU (Or.inl (Or.inr h))
    have hB2 : (τ, negRot * U) ∉ B₂ := fun h => hU (Or.inr h)
    simp only [hS_def, mem_union, not_or] at hUS
    obtain ⟨⟨⟨hz, hn⟩, hd₁⟩, hd₂⟩ := hUS
    simp only [zBad, mem_ofPred_eq, not_or, not_lt] at hz
    have hd₁' : ∀ l, F₁ l U ≤ ENNReal.ofReal L := fun l => by
      by_contra h; exact hd₁ (mem_iUnion.2 ⟨l, not_le.1 h⟩)
    have hd₂' : ∀ l, F₂ l (negRot * U) ≤ ENNReal.ofReal L := fun l => by
      by_contra h; exact hd₂ (mem_iUnion.2 ⟨l, not_le.1 h⟩)
    refine HF P₁ P₂ hI₁ hm₁ hs₁ hsl₁ hI₂ hm₂ hs₂ hsl₂ T hT1 τ hτ U hρ hr hL hz.1 hz.2
      (hNg U hn) ?_ ?_ ?_ ?_
    · exact hd₁'
    · exact hd₂'
    · exact HB₁ τ hτ U hB1
    · exact HB₂ τ hτ (negRot * U) hB2

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D
