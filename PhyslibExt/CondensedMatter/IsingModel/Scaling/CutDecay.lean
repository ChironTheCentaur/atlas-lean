/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutAssembly

/-!
# The frequency decay of `eq:rawdiff` (Qiu, `sec:raw`, piece 3e-4d)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`. About every pairwise distinct `x₀ ∈ (ℝ³)^k`, for `n` large and `X/n` near `x₀`,
the cutoff `ψ = ∏_a χ(Z_a)` (equal to one on `|Z_a| ≤ ρ n`) has
`‖H_ψ(X, ξ)‖ ≤ C max(1, ‖ξ‖/(C₀ q))^{-ηq}` on `[-πn, πn]^{3k}`, with `ηq > 3k + r + 1` for any
prescribed order `r`.

The real cut data come from `CutGeometry.exists_cut_box`; this file turns them into the lattice
gaps of `CutAssembly.mesh_bound` and fixes the constants.
-/

@[expose] public section

open MeasureTheory Finset Metric

namespace StatMech.Ising.Scaling.CutDecay

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutSuffix
open StatMech.Ising.Scaling.CutMesh StatMech.Ising.Scaling.CutAssembly
open StatMech.Ising.Scaling.CutGeometry StatMech.Ising.Scaling.TransferDecay
open StatMech.Ising.Scaling.Transfer

theorem cfg_div {k n : ℕ} (hn : 0 < n) (x₀ : Fin k → Fin 3 → ℝ) (X : Fin k → Site 3)
    (b : Idx k → Fin 3 → ℤ) (R : Idx k → Finset (Fin k)) (m : Idx k → ℤ) (c : Fin k) (l : Fin 3) :
    ((cfg X (fun t => cutDir (b t) (R t)) m c l : ℤ) : ℝ) / n =
      shiftCfg x₀ (fun i => scalePt n (X i) - x₀ i) (fun t => suffixDir (b t) (R t))
        (fun t => (m t : ℝ) / n) univ c l := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [cfg_apply]
  simp only [shiftCfg, scalePt, Pi.sub_apply, cutDir, suffixDir]
  push_cast
  rw [add_div, sum_div]
  congr 1
  · ring
  · refine sum_congr rfl fun t _ => ?_
    split_ifs
    · ring
    · simp

theorem dotZ_div {n : ℕ} (b : Fin 3 → ℤ) (z : Site 3) :
    ((dotZ b z : ℤ) : ℝ) / n = dot b (fun l => (z l : ℝ) / n) := by
  simp only [dotZ, dot]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun l _ => by ring

theorem le_of_real_gap {a b : ℤ} {g : ℝ} (h : (a : ℝ) + g ≤ b) : a + ⌈g⌉ ≤ b := by
  have : ⌈g⌉ ≤ b - a := Int.ceil_le.2 (by push_cast; linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The frequency decay of `eq:rawdiff`, any order `r`** (Qiu `sec:raw`). -/
theorem hcutDecayOrd (r k : ℕ) (x₀ : Fin k → Fin 3 → ℝ)
    (hx₀ : Pairwise fun i i' => x₀ i ≠ x₀ i') :
    ∃ r₀ > 0, ∃ C C₀ η : ℝ, ∃ q N₀ : ℕ, ∃ ρ > 0,
      1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < η ∧ (((k * 3 : ℕ) : ℝ) + r + 1 < η * q) ∧
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
        ∃ ψ : (Fin (k * 3) → ℤ) →₀ ℂ, (∀ Z : Fin (k * 3) → ℤ, (∀ a, (|Z a| : ℝ) ≤ ρ * n) → ψ Z = 1) ∧
          ∀ ξ ∈ freqCube (k * 3) n,
            ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖ ≤ decayMajorant C C₀ η q ξ := by
  classical
  have hx : Function.Injective x₀ := fun i i' h => by
    by_contra hne; exact hx₀ hne h
  obtain ⟨b, R, -, hb, -, -, -, u₀, hu₀, γ, hγ, hγgap, hboxu⟩ := exists_cut_box x₀ hx
  set J := Fintype.card (Idx k)
  let e : Idx k ≃ Fin J := Fintype.equivFin (Idx k)
  set u : ℝ := min u₀ (γ / 64) with hu_def
  have hu : 0 < u := lt_min hu₀ (by positivity)
  have huu₀ : u ≤ u₀ := min_le_left _ _
  have huγ : u ≤ γ / 64 := min_le_right _ _
  obtain ⟨α, β, hαβ, δ, hδ, ρg, hρg, -, hsep⟩ := hboxu u hu huu₀
  obtain ⟨len, hlen, hlent⟩ := exists_pos_lt_all (fun t => β t - α t)
    (fun t => by linarith [(hαβ t).2.1])
  set θ := meshθ u len
  set η : ℝ := θ ^ J
  have hη : 0 < η := pow_pos (meshθ_pos hlen) _
  set q : ℕ := ⌈(((k * 3 : ℕ) : ℝ) + r + 2) / η⌉₊
  have hηq : ((k * 3 : ℕ) : ℝ) + r + 2 ≤ η * q := by
    have := Nat.le_ceil ((((k * 3 : ℕ) : ℝ) + r + 2) / η)
    rw [div_le_iff₀ hη] at this; linarith
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) < q := by
      by_contra h; push Not at h
      have : η * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le h
      have : (0 : ℝ) ≤ ((k * 3 : ℕ) : ℝ) + r := by positivity
      linarith
    exact_mod_cast this
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set ε : ℝ := min (min (γ / 48) (δ / 48)) (1 / 8)
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hεγ : ε ≤ γ / 48 := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ / 48 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 8 := min_le_right _ _
  set r₀ : ℝ := min (γ / 24) (ρg / 2)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀γ : 2 * r₀ ≤ γ / 12 := by have := min_le_left (γ / 24) (ρg / 2); linarith
  have hr₀ρ : 2 * r₀ ≤ ρg := by have := min_le_right (γ / 24) (ρg / 2); linarith
  set K : ℕ := ⌈‖x₀‖ + 2 * r₀ + J * u⌉₊ + 1
  have hK : ‖x₀‖ + 2 * r₀ + J * u + 1 ≤ K := by
    have := Nat.le_ceil (‖x₀‖ + 2 * r₀ + J * u); push_cast [K]; linarith
  set c : ℝ := 2 ^ (k * 3) * 4 / ε + 8 / δ
  have hc0 : 0 < c := by positivity
  have hc4 : 4 ≤ c := by
    have h1 : (1 : ℝ) ≤ 2 ^ (k * 3) := one_le_pow₀ (by norm_num)
    have h2 : 4 ≤ 2 ^ (k * 3) * 4 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have : 0 ≤ 8 / δ := by positivity
    linarith
  have hπc : 1 ≤ Real.pi * c := by nlinarith [Real.pi_gt_three]
  set Bc : ℝ := 2 ^ (k + 2) *
    Real.sqrt (27 * (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ 3 * ((2 * k : ℕ) : ℝ))) ^ k
  set C : ℝ := max 1 (Bc * meshK u len ^ J)
  set Nr : ℝ := 2 + (2 * q + 1) / ε + 16 * q / γ + 16 * q / δ + 4 / len + 2 * q
  set N₀ : ℕ := ⌈Nr⌉₊
  refine ⟨r₀, hr₀, C, Real.pi * c, η, q, N₀, ε, hε, le_max_left _ _, hπc, hη, by linarith, ?_⟩
  intro n hn X hX
  have hnN : Nr ≤ n := (Nat.le_ceil Nr).trans (by exact_mod_cast hn)
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have t1 : 0 ≤ (2 * q + 1) / ε := by positivity
  have t2 : 0 ≤ 16 * q / γ := by positivity
  have t3 : 0 ≤ 16 * q / δ := by positivity
  have t4 : 0 ≤ 4 / len := by positivity
  have hn2R : (2 : ℝ) ≤ n := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by linarith
  have hεn : 2 * q + 1 ≤ ε * n := by
    have : (2 * q + 1) / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hγn : 16 * q ≤ γ * n := by
    have : 16 * q / γ ≤ n := by linarith
    rw [div_le_iff₀ hγ] at this; linarith
  have hδn : 16 * q ≤ δ * n := by
    have : 16 * q / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  have hlenn : 4 ≤ n * len := by
    have : 4 / len ≤ n := by linarith
    rw [div_le_iff₀ hlen] at this; linarith
  have hqn2 : 2 * q ≤ (n : ℝ) := by linarith
  set n' : ℕ := ⌊ε * n⌋₊
  set ℓs : ℕ := ⌊γ * n / 8⌋₊
  set ℓd : ℕ := ⌊δ * n / 8⌋₊
  have hn'le : (n' : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hn'lt : ε * n < n' + 1 := Nat.lt_floor_add_one _
  have hℓsle : (ℓs : ℝ) ≤ γ * n / 8 := Nat.floor_le (by positivity)
  have hℓslt : γ * n / 8 < ℓs + 1 := Nat.lt_floor_add_one _
  have hℓdle : (ℓd : ℝ) ≤ δ * n / 8 := Nat.floor_le (by positivity)
  have hℓdlt : δ * n / 8 < ℓd + 1 := Nat.lt_floor_add_one _
  have hqn : 2 * q ≤ n' := Nat.le_floor (by push_cast; linarith)
  have hℓd1 : 1 ≤ ℓd := Nat.le_floor (by push_cast; linarith)
  have hS : (suppS n' n' q : ℝ) ≤ 3 * ε * n + q := by
    simp only [suppS]; push_cast; linarith
  have hS0 : (0 : ℝ) ≤ suppS n' n' q := by simp only [suppS]; push_cast; positivity
  set v : Idx k → Fin k → Site 3 := fun t => cutDir (b t) (R t)
  set y : Fin k → Fin 3 → ℝ := fun i => scalePt n (X i) - x₀ i
  have hy : ‖y‖ ≤ 2 * r₀ := by
    rw [mem_closedBall, dist_eq_norm] at hX; exact hX
  have hshift : ∀ m : Idx k → ℤ, ∀ c' l, ((cfg X v m c' l : ℤ) : ℝ) =
      n * shiftCfg x₀ y (fun t => suffixDir (b t) (R t)) (fun t => (m t : ℝ) / n) univ c' l := by
    intro m c' l
    rw [← cfg_div hn0 x₀ X b R m c' l]; field_simp; rfl
  have hdotZ : ∀ m : Idx k → ℤ, ∀ t c', ((dotZ (b t) (cfg X v m c') : ℤ) : ℝ) =
      n * dot (b t) (shiftCfg x₀ y (fun t => suffixDir (b t) (R t)) (fun t => (m t : ℝ) / n)
        univ c') := by
    intro m t c'
    rw [← mul_div_cancel₀ ((dotZ (b t) (cfg X v m c') : ℤ) : ℝ) hnR.ne', dotZ_div]
    congr 2; funext l; rw [hshift]; field_simp
  refine ⟨psiCut k q n' n', fun Z hZ => psiCut_eq_one k q n' n' Z fun a => ?_, fun ξ hξ => ?_⟩
  · show |Z a| ≤ ((⌊ε * n⌋₊ : ℕ) : ℤ)
    rw [Int.natCast_floor_eq_floor (by positivity)]
    exact Int.le_floor.2 (by push_cast; exact hZ a)
  have hξ' : ∀ a, |ξ a| ≤ Real.pi * n := fun a => abs_le.2 (hξ a (Set.mem_univ a))
  have hmu : ∀ m : Idx k → ℤ, (∀ t, |(m t : ℝ)| ≤ u * n) → ∀ t, |(m t : ℝ) / n| ≤ u := by
    intro m hm t
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hnR]; exact hm t
  have hgapS : ∀ m : Idx k → ℤ, (∀ t, |(m t : ℝ)| ≤ u * n) → ∀ t, ∀ c ∈ R t, ∀ c' ∈ (R t)ᶜ,
      dotZ (b t) (cfg X v m c') + ⌈γ * n⌉ ≤ dotZ (b t) (cfg X v m c) := by
    intro m hm t c hc c' hc'
    refine le_of_real_gap ?_
    have h := hγgap y (hy.trans hr₀γ) (fun t => (m t : ℝ) / n)
      (fun t => (hmu m hm t).trans huu₀) univ t c hc c' (Finset.mem_compl.1 hc')
    rw [hdotZ, hdotZ]; nlinarith
  have hsepD : ∀ m : Idx k → ℤ, (∀ t, α t ≤ (m t : ℝ) / n ∧ (m t : ℝ) / n ≤ α t + len) →
      ∀ l, ∀ i i', i ≠ i' → ⌈δ * n⌉ ≤ |cfg X v m i l - cfg X v m i' l| := by
    intro m hm l i i' hii
    have h := hsep y (hy.trans hr₀ρ) (fun t => (m t : ℝ) / n)
      (fun t => ⟨(hm t).1, by linarith [(hm t).2, hlent t]⟩) i i' hii l
    refine Int.ceil_le.2 ?_
    push_cast
    rw [hshift, hshift, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h hnR.le |>.trans_eq' (mul_comm _ _)
  have hXb : ∀ i l, |(X i l : ℝ)| ≤ n * (‖x₀‖ + 2 * r₀) := by
    intro i l
    have h1 : |(X i l : ℝ) / n - x₀ i l| ≤ 2 * r₀ :=
      ((norm_le_pi_norm (y i) l).trans (norm_le_pi_norm y i)).trans hy
    have h2 : |x₀ i l| ≤ ‖x₀‖ := (norm_le_pi_norm (x₀ i) l).trans (norm_le_pi_norm x₀ i)
    have h3 : |(X i l : ℝ) / n| ≤ ‖x₀‖ + 2 * r₀ := by
      have := abs_sub_abs_le_abs_sub ((X i l : ℝ) / n) (x₀ i l); linarith
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hnR] at h3; linarith
  have hbox : ∀ m : Idx k → ℤ, (∀ t, |(m t : ℝ)| ≤ u * n) → ∀ i (z : Site 3),
      (∀ l, |z l| ≤ suppS n' n' q) → cfg X v m i + z ∈ symBox 3 (K * n) := by
    intro m hm i z hz
    simp only [symBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro l
    rw [← abs_le]
    have hsum : |∑ t, (m t : ℝ) * (v t i l : ℝ)| ≤ J * (u * n) := by
      calc |∑ t, (m t : ℝ) * (v t i l : ℝ)| ≤ ∑ t, |(m t : ℝ) * (v t i l : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Idx k, u * n := Finset.sum_le_sum fun t _ => by
            rw [abs_mul]
            have := abs_cutDir_le (hb t) (R t) i l
            have h' : |(v t i l : ℝ)| ≤ 1 := by exact_mod_cast this
            calc |(m t : ℝ)| * |(v t i l : ℝ)| ≤ (u * n) * 1 :=
                  mul_le_mul (hm t) h' (abs_nonneg _) (by positivity)
              _ = u * n := mul_one _
        _ = J * (u * n) := by simp [J]
    have hz' : |(z l : ℝ)| ≤ n := by
      have := hz l
      have h1 : ((|z l| : ℤ) : ℝ) ≤ suppS n' n' q := by exact_mod_cast this
      rw [Int.cast_abs] at h1
      have h2 : ε * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hε1 hnR.le
      linarith
    have : |((cfg X v m i l + z l : ℤ) : ℝ)| ≤ K * n := by
      push_cast
      rw [cfg_apply]; push_cast
      calc |(X i l : ℝ) + ∑ t, (m t : ℝ) * (v t i l : ℝ) + z l|
          ≤ |(X i l : ℝ)| + |∑ t, (m t : ℝ) * (v t i l : ℝ)| + |(z l : ℝ)| := abs_add_three _ _ _
        _ ≤ n * (‖x₀‖ + 2 * r₀) + J * (u * n) + n := by gcongr; exact hXb i l
        _ = n * (‖x₀‖ + 2 * r₀ + J * u + 1) := by ring
        _ ≤ n * K := mul_le_mul_of_nonneg_left hK hnR.le
        _ = K * n := mul_comm _ _
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hεnγ : ε * n ≤ γ / 48 * n := mul_le_mul_of_nonneg_right hεγ hnR.le
  have hεnδ : ε * n ≤ δ / 48 * n := mul_le_mul_of_nonneg_right hεδ hnR.le
  have hεn8 : ε * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hε1 hnR.le
  have hGs : 4 * (ℓs : ℤ) + 4 * suppS n' n' q ≤ ⌈γ * n⌉ := by
    have : ((4 * (ℓs : ℤ) + 4 * suppS n' n' q : ℤ) : ℝ) ≤ γ * n := by push_cast; linarith
    exact_mod_cast this.trans (Int.le_ceil _)
  have hGd : 4 * (ℓd : ℤ) + 4 * suppS n' n' q ≤ ⌈δ * n⌉ := by
    have : ((4 * (ℓd : ℤ) + 4 * suppS n' n' q : ℤ) : ℝ) ≤ δ * n := by push_cast; linarith
    exact_mod_cast this.trans (Int.le_ceil _)
  have h8 : 8 * u * n < 2 * ℓs := by
    have := mul_le_mul_of_nonneg_right huγ hnR.le
    nlinarith
  have hn'ge : ε * n / 2 ≤ n' := by linarith
  have hℓdge : δ * n / 16 ≤ ℓd := by linarith
  have hc : (2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓd) ≤ c * q / n := by
    have e1 : c * q / n = 2 ^ (k * 3) * (4 * q / (ε * n)) + 8 * q / (δ * n) := by
      simp only [c]; field_simp
    rw [e1]
    have hεn0 : 0 < ε * n / 2 := by positivity
    have hδn0 : 0 < δ * n / 16 := by positivity
    have a1 : 2 * (q : ℝ) / n' ≤ 4 * q / (ε * n) := by
      calc 2 * (q : ℝ) / n' ≤ 2 * q / (ε * n / 2) :=
            div_le_div_of_nonneg_left (by positivity) hεn0 hn'ge
        _ = 4 * q / (ε * n) := by field_simp; ring
    have a2 : (q : ℝ) / (2 * ℓd) ≤ 8 * q / (δ * n) := by
      calc (q : ℝ) / (2 * ℓd) ≤ q / (2 * (δ * n / 16)) :=
            div_le_div_of_nonneg_left hq0 (by positivity) (by linarith)
        _ = 8 * q / (δ * n) := by field_simp; ring
    have := mul_le_mul_of_nonneg_left a1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k * 3))
    linarith
  have hS3 : 2 * suppS n' n' q + 1 ≤ 3 * (n : ℤ) := by
    have : ((2 * suppS n' n' q + 1 : ℤ) : ℝ) ≤ 3 * n := by push_cast; linarith
    exact_mod_cast this
  have hmain := mesh_bound e hn2 hq1 hqn hℓd1 b R hb X ξ hξ' α hu hlen
    (fun t => (hαβ t).1.le) (fun t => by linarith [hlent t, (hαβ t).2.2]) hlenn h8
    ⌈γ * n⌉ ⌈δ * n⌉ hGs hGd hgapS hsepD (K := K) (R' := K * n) le_rfl hbox hc0 hπc hc
  have hsB := suffB_le k K n n' n' q hn0 hS3
  set m : ℝ := max 1 (‖ξ‖ / (Real.pi * c * q))
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hE : Real.exp (-(η * (q * Real.log m))) = m ^ (-(η * q)) := by
    rw [Real.rpow_def_of_pos hm]; congr 1; ring
  rw [hE] at hmain
  have hmK : 0 ≤ meshK u len ^ J := pow_nonneg (le_trans zero_le_one (one_le_meshK u len)) _
  have hmp : 0 ≤ m ^ (-(η * q)) := Real.rpow_nonneg hm.le _
  refine hmain.trans ?_
  unfold decayMajorant
  refine mul_le_mul_of_nonneg_right ?_ hmp
  exact (mul_le_mul_of_nonneg_right hsB hmK).trans (le_max_right _ _)

end StatMech.Ising.Scaling.CutDecay
