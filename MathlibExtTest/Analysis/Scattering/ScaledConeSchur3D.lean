/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScaledConeSchur3D

/-!
# Tests for `ScaledConeSchur3D` (`BR-11d-2`, piece Q1)

Values of the ratio `r_h(w) = ‖w‖² / q_h(w)`: it is `1` at `h = 1` (no scaling), and `1 / h` on
the normal axis `e₂`, which lies outside every slope cone, so the cone hypothesis is what makes the
bound `r_h ≤ s` uniform in `h`. The kernel identity at the normal axis. Axiom guards.
-/

open MathlibExt.Analysis.Scattering.ScaledConeSchur3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MeasureTheory Real Filter Topology Metric Set

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The normal axis. -/
noncomputable def e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

lemma e₂_apply2 : e₂ 2 = 1 := by simp [e₂]

/-- At `h = 1` the ratio is `1`. -/
example {w : E3} (hw : w ≠ 0) : coneRatio 1 w = 1 := by
  have : ‖w‖ ^ 2 ≠ 0 := by positivity
  simp [coneRatio, scaledSq, this]

/-- On the normal axis the ratio is `1 / h`: unbounded as `h → 0`. -/
theorem coneRatio_e₂ (h : ℝ) : coneRatio h e₂ = h⁻¹ := by
  rw [coneRatio, scaledSq, norm_e₂, e₂_apply2]; ring_nf

/-- The normal axis is in no slope cone. -/
theorem e₂_not_inCone (s : ℝ) : ¬ InCone s e₂ := by
  rw [InCone, norm_e₂, e₂_apply2]; norm_num

/-- `‖Λ_h e₂‖ = h`, as the kernel identity says (`h⁻¹ · h⁻¹ · 1 = h⁻²`). -/
example {h : ℝ} (hh : 0 < h) : (‖scaleMap h e₂‖ ^ 2)⁻¹ = (h ^ 2)⁻¹ := by
  rw [inv_norm_scaleMap_sq hh (by simp [e₂]), coneRatio_e₂ h, norm_e₂]; ring

/-- At `h = 1/2` the off-cone ratio is `2`: no `s < 2` bounds it. -/
theorem coneRatio_half_e₂ : coneRatio (1 / 2) e₂ = 2 := by
  rw [coneRatio_e₂]; norm_num


/-! ## A concrete cone amplitude (review of #1601, F1)

A degree-one homogeneous amplitude with an angular cut, of the shape the curved remainder has near
the diagonal: `b(ξ, ζ) = χ(ξ) χ(ζ) ‖Δ‖ (β(Δ/‖Δ‖) + β(-Δ/‖Δ‖))`. It is a `ConeAmp` with `s = 2`,
`B₀ = 2` (not sharp: the two bumps have disjoint supports, so `B₀ = 1` also holds), `L = 3`, it is
its own swap, it is nonzero at a point, `abs_re_inner_le_coneAmp` and `ConeAmp.mul` (linear
conjugation phase, and the patching-defect multiplier `(χ ξ - χ ζ)²`) fire on it, and dropping the angular cut breaks `cone`.
-/

/-- The tangential axis. -/
noncomputable def e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- The direction `w / ‖w‖` (`0` at `0`). -/
noncomputable def dir (w : E3) : E3 := ‖w‖⁻¹ • w

lemma norm_dir {w : E3} (hw : w ≠ 0) : ‖dir w‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

lemma dir_neg (w : E3) : dir (-w) = -dir w := by simp [dir]

/-- `‖w/‖w‖ - x/‖x‖‖ ≤ 2 ‖w - x‖ / ‖w‖`. -/
lemma norm_dir_sub_le {w : E3} (hw : w ≠ 0) (x : E3) :
    ‖dir w - dir x‖ ≤ 2 * ‖w - x‖ / ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : dir w - dir x = ‖w‖⁻¹ • (w - x) + (‖w‖⁻¹ - ‖x‖⁻¹) • x := by
    simp only [dir, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖‖w‖⁻¹ • (w - x)‖ = ‖w - x‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖w‖⁻¹ - ‖x‖⁻¹) • x‖ ≤ ‖w - x‖ / ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : x = 0
    · simp [hx]; positivity
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have : (‖w‖⁻¹ - ‖x‖⁻¹) * ‖x‖ = (‖x‖ - ‖w‖) / ‖w‖ := by field_simp
    rw [← abs_of_pos hxn, ← abs_mul, abs_of_pos hxn, this, abs_div, abs_of_pos hn]
    gcongr
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le w x
  rw [h1]
  have : 2 * ‖w - x‖ / ‖w‖ = ‖w - x‖ / ‖w‖ + ‖w - x‖ / ‖w‖ := by ring
  linarith

/-- A bump `β` around the tangential axis `e₀`: `C¹`, between `0` and `1`, `1` at `e₀`,
supported in `B(e₀, 1/4)`, with bounded derivative. -/
lemma exists_dirBump : ∃ β : E3 → ℝ, ∃ B : ℝ, 0 ≤ B ∧ ContDiff ℝ 1 β ∧
    (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧ (∀ x y, |β x - β y| ≤ B * ‖x - y‖) ∧
    (∀ x, β x ≠ 0 → ‖x - e₀‖ < 1 / 4) ∧ β e₀ = 1 := by
  let β : ContDiffBump e₀ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := (β.contDiff (n := 1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨β, B, hB0, β.contDiff, fun x => ⟨β.nonneg, β.le_one⟩, fun x y => ?_, fun x hx => ?_,
    β.one_of_mem_closedBall (by simp [β])⟩
  · have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (β : E3 → ℝ))
      (fun z _ => (β.contDiff (n := 1)).differentiable (by norm_num) z) (fun z _ => hB z)
      (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs] at this
  · have : x ∈ Function.support (β : E3 → ℝ) := hx
    rw [β.support_eq, mem_ball, dist_eq_norm] at this
    simpa [β] using this

/-- The homogeneous cone profile `g(w) = ‖w‖ (β(w/‖w‖) + β(-w/‖w‖))`: degree one, even,
supported in the cone of half-angle `arcsin (1/4)` about the tangential axis. -/
noncomputable def coneProfile (β : E3 → ℝ) (w : E3) : ℝ := ‖w‖ * (β (dir w) + β (-dir w))

lemma coneProfile_neg (β : E3 → ℝ) (w : E3) : coneProfile β (-w) = coneProfile β w := by
  simp only [coneProfile, norm_neg, dir_neg, neg_neg]; ring

section profile

variable {β : E3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hβ : ContDiff ℝ 1 β) (h01 : ∀ x, 0 ≤ β x ∧ β x ≤ 1)
  (hL : ∀ x y, |β x - β y| ≤ B * ‖x - y‖) (hs : ∀ x, β x ≠ 0 → ‖x - e₀‖ < 1 / 4)

include h01 in
lemma abs_coneProfile_le (w : E3) : |coneProfile β w| ≤ 2 * ‖w‖ := by
  rw [coneProfile, abs_mul, abs_norm]
  have a := h01 (dir w); have b := h01 (-dir w)
  rw [abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

include hB h01 hL in
lemma coneProfile_lip {w : E3} (hw : w ≠ 0) (x : E3) :
    |coneProfile β x - coneProfile β w| ≤ (2 + 4 * B) * ‖x - w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set S : E3 → ℝ := fun u => β u + β (-u)
  have hS : |S (dir x) - S (dir w)| ≤ 2 * B * ‖dir w - dir x‖ := by
    have l1 := hL (dir x) (dir w)
    have l2 := hL (-dir x) (-dir w)
    rw [neg_sub_neg, norm_sub_rev] at l2
    rw [norm_sub_rev] at l1
    calc |S (dir x) - S (dir w)| = |(β (dir x) - β (dir w)) + (β (-dir x) - β (-dir w))| := by
          simp only [S]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by have := norm_sub_rev (dir x) (dir w); nlinarith)
  have hSx : 0 ≤ S (dir x) ∧ S (dir x) ≤ 2 := by
    have := h01 (dir x); have := h01 (-dir x); simp only [S]; constructor <;> linarith
  have e : coneProfile β x - coneProfile β w =
      (‖x‖ - ‖w‖) * S (dir x) + ‖w‖ * (S (dir x) - S (dir w)) := by
    simp only [coneProfile, S]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_norm, abs_of_nonneg hSx.1]
  have t1 : |‖x‖ - ‖w‖| * S (dir x) ≤ ‖x - w‖ * 2 :=
    mul_le_mul (abs_norm_sub_norm_le x w) hSx.2 hSx.1 (norm_nonneg _)
  have t2 : ‖w‖ * |S (dir x) - S (dir w)| ≤ 4 * B * ‖x - w‖ := by
    calc ‖w‖ * |S (dir x) - S (dir w)| ≤ ‖w‖ * (2 * B * (2 * ‖w - x‖ / ‖w‖)) := by
          refine mul_le_mul_of_nonneg_left (hS.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (norm_dir_sub_le hw x) (by positivity)
      _ = 4 * B * ‖x - w‖ := by rw [norm_sub_rev]; field_simp; ring
  linarith

include hβ in
lemma contDiffAt_coneProfile {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ 1 (coneProfile β) w := by
  have hn : ContDiffAt ℝ 1 (fun w : E3 => ‖w‖) w := contDiffAt_norm ℝ hw
  have hd : ContDiffAt ℝ 1 dir w := (hn.inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id
  exact hn.mul ((hβ.contDiffAt.comp w hd).add (hβ.contDiffAt.comp w hd.neg))

include hs in
lemma inCone_of_coneProfile_ne {w : E3} (hg : coneProfile β w ≠ 0) : InCone 2 w := by
  have hw : w ≠ 0 := by rintro rfl; simp [coneProfile] at hg
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu := norm_dir hw
  -- some bump is nonzero at `± dir w`; either way `|(dir w) 2| < 1/4`
  have key : |dir w 2| < 1 / 4 := by
    have h2 : ∀ v : E3, ‖v - e₀‖ < 1 / 4 → |v 2| < 1 / 4 := fun v hv => by
      have : (v - e₀) 2 = v 2 := by simp [e₀]
      exact lt_of_le_of_lt (this ▸ abs_apply2_le (v - e₀)) hv
    by_cases h : β (dir w) = 0
    · have : β (-dir w) ≠ 0 := by
        intro h'; apply hg; simp [coneProfile, h, h']
      have := h2 _ (hs _ this)
      simpa using this
    · exact h2 _ (hs _ h)
  have hd2 : dir w 2 = ‖w‖⁻¹ * w 2 := by simp [dir]
  have hw2 : w 2 ^ 2 ≤ ‖w‖ ^ 2 / 16 := by
    have : |w 2| ≤ ‖w‖ / 4 := by
      rw [hd2, abs_mul, abs_inv, abs_norm] at key
      rw [inv_mul_eq_div, div_lt_iff₀ hn] at key; linarith
    have h0 := abs_nonneg (w 2)
    nlinarith [sq_abs (w 2)]
  unfold InCone; nlinarith

end profile

/-- A smooth cut-off, `1` on the unit ball, supported in `B(0, 3)` (as in `#1550`'s tests). -/
lemma exists_cutoff : ∃ χ : E3 → ℝ, ∃ M : ℝ, (∀ x ∈ closedBall (0 : E3) 1, χ x = 1) ∧ 0 ≤ M ∧
    ContDiff ℝ 1 χ ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖fderiv ℝ χ x‖ ≤ M / 3) ∧
    tsupport χ ⊆ ball (0 : E3) 3 := by
  obtain ⟨β, hβ⟩ : ∃ β : ContDiffBump (0 : E3), β.rIn = 1 ∧ β.rOut = 2 :=
    ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
  obtain ⟨M, hM⟩ := (β.contDiff (n := 1)).continuous_fderiv (by norm_num)
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨β, 3 * M, fun x hx => β.one_of_mem_closedBall (by rwa [hβ.1]), by positivity,
    β.contDiff, fun x => ?_, fun x => (hM x).trans_eq (by ring), ?_⟩
  · rw [abs_of_nonneg β.nonneg]; exact β.le_one
  · rw [β.tsupport_eq, hβ.2]; exact closedBall_subset_ball (by norm_num)

/-! ## The concrete cone amplitude -/

lemma norm_diff_sub_le (p q : E3 × E3) : ‖(q.1 - q.2) - (p.1 - p.2)‖ ≤ 2 * ‖q - p‖ := by
  have e : (q.1 - q.2) - (p.1 - p.2) = (q - p).1 - (q - p).2 := by simp; abel
  rw [e]
  have h1 := norm_sub_le (q - p).1 (q - p).2
  have h2 := norm_fst_le (q - p)
  have h3 := norm_snd_le (q - p)
  linarith

/-- **A concrete cone amplitude.** `b(ξ, ζ) = χ(ξ) χ(ζ) ‖Δ‖ (β(Δ/‖Δ‖) + β(-Δ/‖Δ‖))`, `Δ = ξ - ζ`,
with `χ` a bump on `B(0, 3)` and `β` a bump on the directions within `1/4` of the tangential axis.
It vanishes on the diagonal exactly to first order, is `C¹` off it, is not `C¹` at it (degree-one
homogeneous), and lives in the slope cone `InCone 2`. -/
theorem exists_coneAmp : ∃ b : E3 × E3 → ℝ, ∃ B₁ : ℝ, ConeAmp b 2 2 B₁ 3 0 ∧
    (fun p : E3 × E3 => b p.swap) = b ∧ 0 < b ((1 / 2 : ℝ) • e₀, 0) := by
  obtain ⟨β, B, hB, hβ, h01, hL, hs, he⟩ := exists_dirBump
  obtain ⟨χ, M, hχ1, hM, hχ, hχb, hχ', hχs⟩ := exists_cutoff
  set a : E3 × E3 → ℝ := fun p => coneProfile β (p.1 - p.2)
  have ha : ∀ p : E3 × E3, p.1 ∈ ball (0 : E3) 3 → p.2 ∈ ball (0 : E3) 3 → p.1 ≠ p.2 →
      |a p| ≤ 2 * ‖p.1 - p.2‖ ∧ ContDiffAt ℝ 1 a p ∧ ‖fderiv ℝ a p‖ ≤ 2 * (2 + 4 * B) := by
    intro p _ _ hp
    have hw : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    refine ⟨abs_coneProfile_le h01 _, ?_, ?_⟩
    · have h2 : ContDiffAt ℝ 1 (fun p : E3 × E3 => p.1 - p.2) p :=
        (contDiff_fst.sub contDiff_snd).contDiffAt
      exact ContDiffAt.comp (g := coneProfile β) p (contDiffAt_coneProfile hβ hw) h2
    · refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs]
      calc |a q - a p| ≤ (2 + 4 * B) * ‖(q.1 - q.2) - (p.1 - p.2)‖ :=
            coneProfile_lip hB h01 hL hw _
        _ ≤ (2 + 4 * B) * (2 * ‖q - p‖) := by gcongr; exact norm_diff_sub_le p q
        _ = 2 * (2 + 4 * B) * ‖q - p‖ := by ring
  have hbd := fun (p : E3 × E3) (hp : p.1 ≠ p.2) =>
    cutAmp_bounds (z₀ := 0) (L := 3) (by norm_num) zero_le_two (by positivity) hM hχ hχb hχ' hχs
      ha hp
  have hχ0 : ∀ x, x ∉ ball (0 : E3) 3 → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχs h))
  refine ⟨cutAmp χ a, _, ⟨by norm_num, by norm_num, zero_le_two, by positivity,
    fun p hp => (hbd p hp).1, fun p => ?_, fun p hp => (hbd p hp).2.2, fun p hp => ?_,
    fun p hp => ?_⟩, ?_, ?_⟩
  · by_cases hp : p.1 = p.2
    · simp [cutAmp, hp]
    · exact (hbd p hp).2.1
  · by_cases h : p.1 = p.2
    · simp [cutAmp, h]
    rw [cutAmp_of_ne h]
    have : a p = 0 := by
      by_contra hne; exact hp (inCone_of_coneProfile_ne hs hne)
    rw [this, mul_zero]
  · by_cases h : p.1 = p.2
    · simp [cutAmp, h]
    rw [cutAmp_of_ne h]
    rcases hp with hp | hp <;> simp [hχ0 _ hp]
  · funext p
    by_cases h : p.1 = p.2
    · simp [cutAmp, h]
    have h' : p.swap.1 ≠ p.swap.2 := fun e => h e.symm
    rw [cutAmp_of_ne h', cutAmp_of_ne h]
    simp only [Prod.fst_swap, Prod.snd_swap, a]
    rw [← neg_sub, coneProfile_neg]; ring
  · have hne : ((1 / 2 : ℝ) • e₀, (0 : E3)).1 ≠ ((1 / 2 : ℝ) • e₀, (0 : E3)).2 := by
      simp [e₀]
    rw [cutAmp_of_ne hne]
    have hx : (1 / 2 : ℝ) • e₀ ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_iff_norm, sub_zero, norm_smul, norm_e₀]; norm_num
    have hd : dir ((1 / 2 : ℝ) • e₀) = e₀ := by
      rw [dir, norm_smul, norm_e₀, smul_smul]; norm_num
    simp only [a, sub_zero, hχ1 _ hx, hχ1 0 (by simp), coneProfile, hd, he, norm_smul, norm_e₀]
    have := (h01 (-e₀)).1
    norm_num; positivity

/-- **`#1601`'s form bound fires on it**, for every `h ∈ (0, 1]` and `λ > 0`. -/
example {h lam : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hlam : 0 < lam) : ∃ b : E3 × E3 → ℝ, ∃ B₁ : ℝ,
    ∃ hb : ConeAmp b 2 2 B₁ 3 0, ∃ hb' : ConeAmp (fun p => b p.swap) 2 2 B₁ 3 0,
    0 < b ((1 / 2 : ℝ) • e₀, 0) ∧ ∀ f : SchwartzMap E3 ℂ,
    |(inner ℂ ((offDiagAmplitude_coneAmp hb hh hh1 (by norm_num : 2 * (3 : ℝ) < 3 * 3)).op
        (f.toLp 2)) (f.toLp 2)).re| ≤
      4 * π * (3 * 3) * √(lam * (3 * 3 * (2 * 2)) ^ 2 +
        3 * (2 * B₁ + 4 * (2 + 2 * 2 ^ 2) * 2 + 2 * (2 * 2)) ^ 2 / 4) *
        ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  obtain ⟨b, B₁, hb, hsw, hpos⟩ := exists_coneAmp
  have hb' : ConeAmp (fun p => b p.swap) 2 2 B₁ 3 0 := by rw [hsw]; exact hb
  exact ⟨b, B₁, hb, hb', hpos, fun f => abs_re_inner_le_coneAmp hb hb' hh hh1 hlam f⟩

/-- The linear conjugation phase `m(ξ, ζ) = e^{⟨v, ξ⟩ - ⟨v, ζ⟩}`. -/
noncomputable def linPhase (v : E3) (p : E3 × E3) : ℝ := Real.exp (inner ℝ v (p.1 - p.2))

lemma linPhase_bounds (v : E3) {L : ℝ} (p : E3 × E3)
    (h1 : p.1 ∈ closedBall (0 : E3) L) (h2 : p.2 ∈ closedBall (0 : E3) L) :
    |linPhase v p| ≤ Real.exp (2 * L * ‖v‖) ∧
      ‖fderiv ℝ (linPhase v) p‖ ≤ Real.exp (2 * L * ‖v‖) * (2 * ‖v‖) := by
  have hr : ‖p.1 - p.2‖ ≤ 2 * L := by
    have := norm_sub_le p.1 p.2
    rw [mem_closedBall_iff_norm, sub_zero] at h1 h2; linarith
  have hin : inner ℝ v (p.1 - p.2) ≤ 2 * L * ‖v‖ :=
    (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg v])
  have hE : Real.exp (inner ℝ v (p.1 - p.2)) ≤ Real.exp (2 * L * ‖v‖) := Real.exp_le_exp.2 hin
  set T : E3 × E3 →L[ℝ] ℝ := (innerSL ℝ v).comp diffCLM
  have hT : ∀ q : E3 × E3, T q = inner ℝ v (q.1 - q.2) := fun q => by simp [T, diffCLM, inner_sub_right]
  have hd : HasFDerivAt (linPhase v) (Real.exp (T p) • T) p := by
    have := (T.hasFDerivAt (x := p)).exp
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [linPhase, hT])
  refine ⟨?_, ?_⟩
  · rw [linPhase, abs_of_pos (Real.exp_pos _)]; exact hE
  · rw [hd.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hT]
    refine mul_le_mul hE ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
      (Real.exp_pos _).le
    rw [mul_comm 2]
    exact mul_le_mul (innerSL_apply_norm ℝ v).le norm_diffCLM_le (norm_nonneg _) (norm_nonneg _)

/-- **`ConeAmp.mul` fires on the concrete amplitude and a linear conjugation phase**: the product is a
cone amplitude with `B₀ = 2 e^{6‖v‖}`, and is still nonzero at the test point. -/
example (v : E3) : ∃ b : E3 × E3 → ℝ, ∃ B₁ : ℝ,
    ConeAmp (fun p => b p * linPhase v p) 2 (Real.exp (2 * 3 * ‖v‖) * 2) B₁ 3 0 ∧
    0 < b ((1 / 2 : ℝ) • e₀, 0) * linPhase v ((1 / 2 : ℝ) • e₀, 0) := by
  obtain ⟨b, B₁, hb, -, hpos⟩ := exists_coneAmp
  refine ⟨b, _, hb.mul (by positivity) (by positivity)
    (fun p _ => (((innerSL ℝ v).comp diffCLM).contDiff.exp.contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [linPhase, diffCLM, inner_sub_right]))
    (fun p h1 h2 => linPhase_bounds v p h1 h2), mul_pos hpos (Real.exp_pos _)⟩

/-- The patching-defect multiplier `(χ ξ - χ ζ)²` of a `C¹` cut-off with `‖Dχ‖ ≤ K`: on the ball
of radius `L` it is at most `(2 L K)²` with derivative at most `8 L K²`. -/
lemma sqDiff_bounds {χ : E3 → ℝ} {K L : ℝ} (hχ : ContDiff ℝ 1 χ) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (p : E3 × E3) (h1 : p.1 ∈ closedBall (0 : E3) L) (h2 : p.2 ∈ closedBall (0 : E3) L) :
    |(χ p.1 - χ p.2) * (χ p.1 - χ p.2)| ≤ (2 * L * K) ^ 2 ∧
      ‖fderiv ℝ (fun q : E3 × E3 => (χ q.1 - χ q.2) * (χ q.1 - χ q.2)) p‖ ≤ 8 * L * K ^ 2 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hdiff : ∀ x, HasFDerivAt χ (fderiv ℝ χ x) x :=
    fun x => ((hχ.differentiable (by norm_num)) x).hasFDerivAt
  have hlip : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ := fun x y => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := χ)
      (fun z _ => (hdiff z).differentiableAt) (fun z _ => hK z) (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hr : ‖p.1 - p.2‖ ≤ 2 * L := by
    have := norm_sub_le p.1 p.2
    rw [mem_closedBall_iff_norm, sub_zero] at h1 h2; linarith
  have ha : |χ p.1 - χ p.2| ≤ 2 * L * K := by
    have := hlip p.1 p.2; nlinarith
  have hL : 0 ≤ L := by
    rw [mem_closedBall_iff_norm, sub_zero] at h1; exact (norm_nonneg _).trans h1
  set D : E3 × E3 →L[ℝ] ℝ := (fderiv ℝ χ p.1).comp (ContinuousLinearMap.fst ℝ E3 E3) -
    (fderiv ℝ χ p.2).comp (ContinuousLinearMap.snd ℝ E3 E3)
  have hd : HasFDerivAt (fun q : E3 × E3 => χ q.1 - χ q.2) D p :=
    ((hdiff p.1).comp p hasFDerivAt_fst).sub ((hdiff p.2).comp p hasFDerivAt_snd)
  have hD : ‖D‖ ≤ 2 * K := by
    refine (norm_sub_le _ _).trans ?_
    have e1 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ χ p.1) (ContinuousLinearMap.fst ℝ E3 E3))
    have e2 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ χ p.2) (ContinuousLinearMap.snd ℝ E3 E3))
    have f1 := ContinuousLinearMap.norm_fst_le ℝ E3 E3
    have f2 := ContinuousLinearMap.norm_snd_le ℝ E3 E3
    have k1 := hK p.1; have k2 := hK p.2
    have n1 := norm_nonneg (fderiv ℝ χ p.1); have n2 := norm_nonneg (fderiv ℝ χ p.2)
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [abs_mul, sq]; exact mul_le_mul ha ha (abs_nonneg _) (by positivity)
  · have hm : HasFDerivAt (fun q : E3 × E3 => (χ q.1 - χ q.2) * (χ q.1 - χ q.2))
        ((χ p.1 - χ p.2) • D + (χ p.1 - χ p.2) • D) p := hd.mul hd
    rw [hm.fderiv]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have hn := norm_nonneg D
    nlinarith [abs_nonneg (χ p.1 - χ p.2)]

/-- **`ConeAmp.mul` fires on the patching-defect multiplier** `(χ ξ - χ ζ)²` (review of #1609):
`m₀ = (2 L K)²`, `m₁ = 8 L K²` with `L = 3`. -/
example {χ : E3 → ℝ} {K : ℝ} (hχ : ContDiff ℝ 1 χ) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) :
    ∃ b : E3 × E3 → ℝ, ∃ B₁ : ℝ,
      ConeAmp (fun p => b p * ((χ p.1 - χ p.2) * (χ p.1 - χ p.2))) 2 ((2 * 3 * K) ^ 2 * 2) B₁ 3 0 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨b, B₁, hb, -, -⟩ := exists_coneAmp
  have hs : ContDiff ℝ 1 (fun q : E3 × E3 => (χ q.1 - χ q.2) * (χ q.1 - χ q.2)) :=
    ((hχ.comp contDiff_fst).sub (hχ.comp contDiff_snd)).mul
      ((hχ.comp contDiff_fst).sub (hχ.comp contDiff_snd))
  exact ⟨b, _, hb.mul (by positivity) (by positivity) (fun p _ => hs.contDiffAt)
    (fun p h1 h2 => sqDiff_bounds hχ hK p h1 h2)⟩

/-! ## Negative control: the angular cut is needed -/

/-- Without the angular bump, `‖ξ - ζ‖` times a cut-off is in no slope cone: it is nonzero on the
normal axis, which `InCone s` excludes for every `s`. -/
example {χ : E3 → ℝ} (hχ : ∀ x ∈ closedBall (0 : E3) 1, χ x = 1) {s B₀ B₁ L : ℝ} :
    ¬ ConeAmp (fun p : E3 × E3 => χ p.1 * χ p.2 * ‖p.1 - p.2‖) s B₀ B₁ L 0 := fun hb => by
  set e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hn : ‖e₂‖ = 1 := by simp [e₂]
  have hc : ¬ InCone s (e₂ - 0) := by
    rw [sub_zero, InCone, hn]; simp [e₂]
  have := hb.cone (e₂, 0) hc
  simp only [sub_zero, hn, hχ e₂ (by simp [hn]), hχ 0 (by simp)] at this
  norm_num at this

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.offDiagAmplitude_coneAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms offDiagAmplitude_coneAmp

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.abs_re_inner_le_coneAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_inner_le_coneAmp

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.ConeAmp.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ConeAmp.mul

/--
info: 'MathlibExt.Analysis.Scattering.ScaledConeSchur3D.inv_norm_scaleMap_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_norm_scaleMap_sq
/--
info: '_private.MathlibExtTest.Analysis.Scattering.ScaledConeSchur3D.0.exists_coneAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_coneAmp
/--
info: '_private.MathlibExtTest.Analysis.Scattering.ScaledConeSchur3D.0.sqDiff_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqDiff_bounds
