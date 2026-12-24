/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutMesh

/-!
# The decay of `H` near a pairwise distinct configuration (Qiu, `sec:raw`, piece 3e-4b)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: "Apply this successively in reverse order, always keeping the remaining
parameters on their real meshes". The parameters are the shifts `m_t` along the cut directions
`v_t = b_t 𝟙_{R_t}` of `CutGeometry.exists_cut_box`; the configuration is `X + Σ_t m_t v_t`.

* `mesh_bound`: lattice form. If every cut keeps a gap `G_s ≥ 4ℓ_s + 4S` for `|m_t| ≤ un`, and on
  the box `m_t/n ∈ [α_t, α_t + len]` all coordinates of distinct labels differ by `G_d ≥ 4ℓ_d + 4S`,
  then `|H_ψ(X)| ≤ suffB · K^J · e^{−θ^J M}`, `M = q log max(1, ‖ξ‖/(πcq))`
  (`TransferDecay.norm_le_of_mesh_iter`, with the slices of `CutPlanes.exists_Hcut_slice_of_gap`
  and the box values of `CutMesh.norm_Hcut_le_exp`).
-/

@[expose] public section

open MeasureTheory Finset

namespace StatMech.Ising.Scaling.CutAssembly

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.HcutSmeared StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutSuffix
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.CutoffCalculus StatMech.Ising.Scaling.CutMesh
open StatMech.Ising.Scaling.CutGeometry StatMech.Ising.Scaling.TransferDecay

/-- The configuration `X + Σ_t m_t v_t`. -/
def cfg {k : ℕ} {ι : Type*} [Fintype ι] (X : Fin k → Site 3) (v : ι → Fin k → Site 3)
    (m : ι → ℤ) : Fin k → Site 3 :=
  X + ∑ t, m t • v t

theorem cfg_apply {k : ℕ} {ι : Type*} [Fintype ι] (X : Fin k → Site 3) (v : ι → Fin k → Site 3)
    (m : ι → ℤ) (c : Fin k) (l : Fin 3) :
    cfg X v m c l = X c l + ∑ t, m t * v t c l := by
  simp [cfg, Finset.sum_apply]

/-- Moving one parameter: `cfg (m₀ + m' 𝟙_{t₀}) = cfg m₀ + m' v_{t₀}`. -/
theorem cfg_update {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Fin k → Site 3)
    (v : ι → Fin k → Site 3) (m₀ : ι → ℤ) (t₀ : ι) (hm₀ : m₀ t₀ = 0) (m' : ℤ) :
    cfg X v (Function.update m₀ t₀ m') = cfg X v m₀ + m' • v t₀ := by
  have : (fun t => Function.update m₀ t₀ m' t • v t) =
      fun t => m₀ t • v t + if t = t₀ then m' • v t₀ else 0 := by
    funext t
    by_cases ht : t = t₀
    · subst ht; simp [hm₀]
    · simp [ht]
  simp only [cfg]
  rw [this, sum_add_distrib, sum_ite_eq' univ t₀, add_assoc]
  simp only [mem_univ, ite_true]

theorem abs_cutDir_le {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {k : ℕ}
    (U : Finset (Fin k)) (i : Fin k) (l : Fin 3) : |cutDir b U i l| ≤ 1 := by
  simp only [cutDir]
  split_ifs
  · rcases hb with rfl | ⟨c', hc', rfl⟩
    · by_cases h : l = c
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · by_cases h : l = c
      · subst h; simp [Pi.single_eq_of_ne hc'.symm]
      · by_cases h' : l = c'
        · subst h'; simp [Pi.single_eq_of_ne h]
        · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  · simp

theorem round_mul_div (n : ℕ) (hn : 0 < n) (m : ℤ) : round ((n : ℝ) * ((m : ℝ) / n)) = m := by
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), round_intCast]

/-- **The mesh bound** (lattice form). -/
theorem mesh_bound {k n J : ℕ} (e : Idx k ≃ Fin J) (hn : 2 ≤ n) {q r' n' ℓs ℓd : ℕ}
    (hq : 1 ≤ q) (hqn : 2 * q ≤ n') (hℓd : 1 ≤ ℓd)
    (b : Idx k → Fin 3 → ℤ) (R : Idx k → Finset (Fin k)) (hb : ∀ t, IsAllowedNormal (b t) t.2.2)
    (X : Fin k → Site 3) (ξ : Fin (k * 3) → ℝ) (hξ : ∀ a, |ξ a| ≤ Real.pi * n)
    {u len : ℝ} (α : Idx k → ℝ) (hu : 0 < u) (hlen : 0 < len) (hα : ∀ t, -u ≤ α t)
    (hαlen : ∀ t, α t + len ≤ u) (hn4 : 4 ≤ n * len) (h8 : 8 * u * n < 2 * ℓs)
    (Gs Gd : ℤ) (hGs : 4 * (ℓs : ℤ) + 4 * suppS r' n' q ≤ Gs)
    (hGd : 4 * (ℓd : ℤ) + 4 * suppS r' n' q ≤ Gd)
    (hgapS : ∀ m : Idx k → ℤ, (∀ t, |(m t : ℝ)| ≤ u * n) → ∀ t, ∀ c ∈ R t, ∀ c' ∈ (R t)ᶜ,
      dotZ (b t) (cfg X (fun t => cutDir (b t) (R t)) m c') + Gs ≤
        dotZ (b t) (cfg X (fun t => cutDir (b t) (R t)) m c))
    (hsepD : ∀ m : Idx k → ℤ, (∀ t, α t ≤ (m t : ℝ) / n ∧ (m t : ℝ) / n ≤ α t + len) →
      ∀ l, ∀ i i', i ≠ i' → Gd ≤ |cfg X (fun t => cutDir (b t) (R t)) m i l -
        cfg X (fun t => cutDir (b t) (R t)) m i' l|)
    {K R' : ℕ} (hR' : R' ≤ K * n)
    (hbox : ∀ m : Idx k → ℤ, (∀ t, |(m t : ℝ)| ≤ u * n) → ∀ i (z : Site 3),
      (∀ l, |z l| ≤ suppS r' n' q) → cfg X (fun t => cutDir (b t) (R t)) m i + z ∈ symBox 3 R')
    {c : ℝ} (hc0 : 0 < c) (hπc : 1 ≤ Real.pi * c)
    (hc : (2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓd) ≤ c * q / n) :
    ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k X)‖ ≤
      suffB k K n r' n' q * meshK u len ^ J *
        Real.exp (-(meshθ u len ^ J * (q * Real.log (max 1 (‖ξ‖ / (Real.pi * c * q)))))) := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hπ := Real.pi_pos
  set v : Idx k → Fin k → Site 3 := fun t => cutDir (b t) (R t)
  set M : ℝ := q * Real.log (max 1 (‖ξ‖ / (Real.pi * c * q)))
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))
  have hξn : ‖ξ‖ ≤ Real.pi * n :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by rw [Real.norm_eq_abs]; exact hξ a
  have hMn : M ≤ Real.pi * n := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : Real.log (max 1 (‖ξ‖ / (Real.pi * c * q))) ≤ ‖ξ‖ / (Real.pi * c * q) := by
      rcases le_total 1 (‖ξ‖ / (Real.pi * c * q)) with h | h
      · rw [max_eq_right h]
        exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      · rw [max_eq_left h, Real.log_one]; positivity
    calc M ≤ q * (‖ξ‖ / (Real.pi * c * q)) := mul_le_mul_of_nonneg_left h1 hq0.le
      _ = ‖ξ‖ / (Real.pi * c) := by field_simp
      _ ≤ ‖ξ‖ := div_le_self (norm_nonneg _) hπc
      _ ≤ _ := hξn
  let Gf : (Fin J → ℝ) → ℂ := fun p =>
    Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k (cfg X v fun t => round (n * p (e t))))
  have hG0 : Gf 0 = Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k X) := by
    simp [Gf, cfg]
  have hmesh : ∀ p : Fin J → ℝ, (∀ i, IsMesh n (p i) ∧ |p i| ≤ u) →
      ∀ t, (round ((n : ℝ) * p (e t)) : ℝ) = n * p (e t) ∧
        |(round ((n : ℝ) * p (e t)) : ℝ)| ≤ u * n := by
    intro p hp t
    obtain ⟨⟨m, hm⟩, hpu⟩ := hp (e t)
    rw [hm, round_mul_div n hn0 m]
    refine ⟨by field_simp, ?_⟩
    rw [hm, abs_div, Nat.abs_cast, div_le_iff₀ hnR] at hpu
    exact hpu
  rw [← hG0]
  refine norm_le_of_mesh_iter (fun j => α (e.symm j)) hu hlen (fun j => hα _) (fun j => hαlen _)
    hn4 hM0 hMn Gf ?_ ?_
  · -- the slices
    intro j p hp
    set t₀ := e.symm j
    let m₀ : Idx k → ℤ := Function.update (fun t => round ((n : ℝ) * p (e t))) t₀ 0
    have hm₀ : ∀ t, |(m₀ t : ℝ)| ≤ u * n := by
      intro t
      by_cases ht : t = t₀
      · subst ht
        simp only [m₀, Function.update_self, Int.cast_zero, abs_zero]
        positivity
      · simp only [m₀, Function.update_of_ne ht]; exact (hmesh p hp t).2
    obtain ⟨f, hf, hfC, hfj⟩ := exists_Hcut_slice_of_gap (hb t₀) hn ξ (cfg X v m₀)
      (ptProd k fun _ => cutoffFs q r' n') (R t₀) (suppS r' n' q)
      (fun i z hz l => by
        have hz' := Finsupp.support_onFinset_subset hz
        rw [Fintype.mem_piFinset] at hz'
        have := support_cutoffFs q r' n' (z l) (hz' l); unfold suppS; linarith)
      ℓs Gs hGs (hgapS m₀ hm₀ t₀) hR'
      (fun i z hz => hbox m₀ hm₀ i z fun l => by
        have hz' := Finsupp.support_onFinset_subset hz
        rw [Fintype.mem_piFinset] at hz'
        have := support_cutoffFs q r' n' (z l) (hz' l); unfold suppS; linarith) h8
    refine ⟨f, hf, fun z hz => (hfC z hz).trans (slice_const_le K n q r' n' (R t₀)), ?_⟩
    intro m' hm'
    have hm'2 : -(2 * ℓs : ℤ) < m' := by
      rw [abs_div, Nat.abs_cast, div_le_iff₀ hnR] at hm'
      have h1 := neg_abs_le (m' : ℝ)
      have h2 : -(2 * (ℓs : ℝ)) < m' := by nlinarith
      exact_mod_cast h2
    rw [hfj m' hm'2]
    simp only [Gf]
    unfold psiCut
    rw [prodCut_eq_ptCut]
    have hupd : (fun t => round ((n : ℝ) * Function.update p j ((m' : ℝ) / n) (e t))) =
        Function.update m₀ t₀ m' := by
      funext t
      by_cases ht : t = t₀
      · subst ht
        simp only [t₀, Equiv.apply_symm_apply, Function.update_self, m₀]
        exact round_mul_div n hn0 m'
      · have hj : e t ≠ j := fun h => ht (by simp only [t₀, ← h, Equiv.symm_apply_apply])
        simp only [m₀, Function.update_of_ne ht, Function.update_of_ne hj]
    rw [hupd, cfg_update X v m₀ t₀ (by simp [m₀]) m']
  · -- the box values
    intro p hp
    have hp' : ∀ i, IsMesh n (p i) ∧ |p i| ≤ u := fun i =>
      ⟨(hp i).1, abs_le.2 ⟨(hα _).trans (hp i).2.1, (hp i).2.2.trans (hαlen _)⟩⟩
    set m : Idx k → ℤ := fun t => round ((n : ℝ) * p (e t))
    have hmb : ∀ t, |(m t : ℝ)| ≤ u * n := fun t => (hmesh p hp' t).2
    have hmbox : ∀ t, α t ≤ (m t : ℝ) / n ∧ (m t : ℝ) / n ≤ α t + len := by
      intro t
      have h := (hmesh p hp' t).1
      have he : (m t : ℝ) / n = p (e t) := by rw [h]; field_simp
      rw [he]
      have := (hp (e t)).2
      simpa only [Equiv.symm_apply_apply] using this
    have := norm_Hcut_le_exp hn hq hqn ξ hξ (cfg X v m) ℓd hℓd Gd hGd (hsepD m hmbox) hR'
      (hbox m hmb) hc0 hc
    exact this

end StatMech.Ising.Scaling.CutAssembly
