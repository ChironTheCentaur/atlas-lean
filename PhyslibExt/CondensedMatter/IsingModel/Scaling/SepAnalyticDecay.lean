/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutDecay

/-!
# Factorial-uniform frequency decay for `eq:rawdiff` (rung A1 of the separated-density analyticity)

`CutDecay.hcutDecayOrd r k` fixes the order `r` before the constants, so the uniformity of its
proof in `r` is not visible in `RawDiffOrder.HcutDecayOrd`. In that proof the order enters only
through the decay index `q = ⌈(3k + r + 2)/η⌉`; the radius `r₀`, the constants `C`, `C₀ = πc`, the
rate `η` and the cutoff scale `ρ` depend on `x₀` alone, and only the lattice threshold `N₀` grows
with `q`. Here the same proof is stated with `q` free:

* `hcutDecayUnif k x₀`: `∃ r₀ C C₀ η ρ, ∀ q ≥ 1, ∃ N₀, ∀ n ≥ N₀, ...,
  ‖H_ψ(X, ξ)‖ ≤ C max(1, ‖ξ‖/(C₀ q))^{-ηq}` on `[-πn, πn]^{3k}`.

This is what makes the `m`-th difference constants grow at most like `C'^m m!` (rung A2).
-/

@[expose] public section

open MeasureTheory Finset Metric

namespace StatMech.Ising.Scaling.SepAnalytic

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutSuffix
open StatMech.Ising.Scaling.CutMesh StatMech.Ising.Scaling.CutAssembly
open StatMech.Ising.Scaling.CutGeometry StatMech.Ising.Scaling.TransferDecay
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.CutDecay

/-- **The frequency decay of `eq:rawdiff`, uniformly in the decay index `q`**: about every
pairwise distinct `x₀` the radius, the constants `C`, `C₀`, the rate `η` and the cutoff scale `ρ`
are fixed once; every `q ≥ 1` then holds from some lattice size on. -/
theorem hcutDecayUnif (k : ℕ) (x₀ : Fin k → Fin 3 → ℝ)
    (hx₀ : Pairwise fun i i' => x₀ i ≠ x₀ i') :
    ∃ r₀ > 0, ∃ C C₀ η ρ : ℝ, 0 < ρ ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < η ∧
      ∀ q : ℕ, 1 ≤ q → ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
        ∃ ψ : (Fin (k * 3) → ℤ) →₀ ℂ,
          (∀ Z : Fin (k * 3) → ℤ, (∀ a, (|Z a| : ℝ) ≤ ρ * n) → ψ Z = 1) ∧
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
  refine ⟨r₀, hr₀, C, Real.pi * c, η, ε, hε, le_max_left _ _, hπc, hη, fun q hq1 => ?_⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  set Nr : ℝ := 2 + (2 * q + 1) / ε + 16 * q / γ + 16 * q / δ + 4 / len + 2 * q
  set N₀ : ℕ := ⌈Nr⌉₊
  refine ⟨N₀, ?_⟩
  intro n hn X hX
  have hnN : Nr ≤ n := (Nat.le_ceil Nr).trans (by exact_mod_cast hn)
  obtain ⟨hn2, hlenn, hqn, hℓd1, hSn, hGs, hGd, h8, hc, hS3⟩ :=
    thresholds (k := k) hq1 hε hγ hδ hlen hεγ hεδ hε1 huγ hnN
  have hn0 : 0 < n := by omega
  set n' : ℕ := ⌊ε * n⌋₊
  set v : Idx k → Fin k → Site 3 := fun t => cutDir (b t) (R t)
  set y : Fin k → Fin 3 → ℝ := fun i => scalePt n (X i) - x₀ i
  have hy : ‖y‖ ≤ 2 * r₀ := by
    rw [mem_closedBall, dist_eq_norm] at hX; exact hX
  refine ⟨psiCut k q n' n', fun Z hZ => psiCut_eq_one k q n' n' Z fun a => ?_, fun ξ hξ => ?_⟩
  · change |Z a| ≤ ((⌊ε * n⌋₊ : ℕ) : ℤ)
    rw [Int.natCast_floor_eq_floor (by positivity)]
    exact Int.le_floor.2 (by push_cast; exact hZ a)
  have hξ' : ∀ a, |ξ a| ≤ Real.pi * n := fun a => abs_le.2 (hξ a (Set.mem_univ a))
  have hgapS := gapS_of hn0 x₀ X b R (γ := γ) (u := u) fun s hs =>
    hγgap y (hy.trans hr₀γ) s (fun t => (hs t).trans huu₀) univ
  have hsepD := sepD_of hn0 x₀ X b R (δ := δ) (α := α) (len := len) fun s hs a a' h l =>
    hsep y (hy.trans hr₀ρ) s (fun t => ⟨(hs t).1, by linarith [(hs t).2, hlent t]⟩) a a' h l
  have hbox := box_of hn0 x₀ X b R hb (u := u) hy hK hSn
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

end StatMech.Ising.Scaling.SepAnalytic
