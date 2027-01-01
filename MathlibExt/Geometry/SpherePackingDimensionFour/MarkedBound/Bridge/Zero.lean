/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Domains

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge for mark bounds `ū_r ≥ 0`

`markedData_of` asks every `ū_r > 0`. The systems with a pole (`PoleCertF`, `poleCls`) have a class
with `ū_r = 0`: it has no marked label, its points have mark `0` on the domain of the identity
(`MarkShape`), and `ω_0 = 1` on it (`D4Packing.Engine.omega`; `om` is `1 − a/0 = 1` too). This file
proves the bridge for `ū_r ≥ 0`, when the classes with `ū_r = 0` have no forms of state `α = 1`
(`fd.nr 1 r = 0`): the random forms read `Q_k` only at the labels of `S.Lab`, and the marked
labels of the classes with `ū_r = 0` meet only marks `u_i = 0`.

* `grand_eq0`: the random form over points, for marks that vanish where `ū = 0`.
* `ups_eq0`, `isCertificateF0`, `rowIdentity_of0`, `markedData_of0`: `ups_eq`, `isCertificateF`,
  `rowIdentity_of`, `markedData_of` with `0 ≤ ū_r` in place of `0 < ū_r`.
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The label of the point `i` for the marked point `M`, on all labels `C × Bool`. -/
noncomputable def lab0 (cls : ι → C) (M i : ι) : C × Bool := (cls i, decide (i = M))

omit [Fintype C] in
/-- `Σ_M u_M Q[ℓ^M_i, ℓ^M_i] = u_i Q[r_i′, r_i′] + (1 − u_i) Q[r_i, r_i]` on all labels. -/
theorem sum_lab0_diag (cls : ι → C) (Q : C × Bool → C × Bool → ℝ) (u : ι → ℝ)
    (hu : ∑ i, u i = 1) (i : ι) :
    (∑ M, u M * Q (lab0 cls M i) (lab0 cls M i)) =
      u i * Q (cls i, true) (cls i, true) + (1 - u i) * Q (cls i, false) (cls i, false) := by
  have key : ∀ M, u M * Q (lab0 cls M i) (lab0 cls M i) =
      u M * Q (cls i, false) (cls i, false) +
        (if M = i then u M * (Q (cls i, true) (cls i, true) - Q (cls i, false) (cls i, false))
          else 0) := by
    intro M
    by_cases h : M = i
    · subst h; simp [lab0]; ring
    · have h' : i ≠ M := fun e => h e.symm
      simp [lab0, h, h']
  rw [sum_congr rfl fun M _ => key M, sum_add_distrib, ← sum_mul, hu, sum_ite_eq']
  simp; ring

omit [Fintype C] in
/-- `Σ_M u_M Q[ℓ^M_i, ℓ^M_j] = u_i Q[r_i′, r_j] + u_j Q[r_i, r_j′] + (1 − u_i − u_j) Q[r_i, r_j]`
for `i ≠ j`, on all labels. -/
theorem sum_lab0_off (cls : ι → C) (Q : C × Bool → C × Bool → ℝ) (u : ι → ℝ)
    (hu : ∑ i, u i = 1) {i j : ι} (hij : i ≠ j) :
    (∑ M, u M * Q (lab0 cls M i) (lab0 cls M j)) =
      u i * Q (cls i, true) (cls j, false) + u j * Q (cls i, false) (cls j, true)
        + (1 - u i - u j) * Q (cls i, false) (cls j, false) := by
  set P := Q (cls i, false) (cls j, false)
  have key : ∀ M, u M * Q (lab0 cls M i) (lab0 cls M j) =
      u M * P + (if M = i then u M * (Q (cls i, true) (cls j, false) - P) else 0)
        + (if M = j then u M * (Q (cls i, false) (cls j, true) - P) else 0) := by
    intro M
    by_cases h1 : M = i
    · subst h1
      have h2 : ¬ M = j := hij
      have h2' : j ≠ M := fun e => hij e.symm
      simp [lab0, h2, h2', P]; ring
    · by_cases h2 : M = j
      · subst h2
        have h1' : i ≠ M := hij
        simp [lab0, h1, h1', P]; ring
      · have h1' : i ≠ M := fun e => h1 e.symm
        have h2' : j ≠ M := fun e => h2 e.symm
        simp [lab0, h1, h2, h1', h2', P]
  rw [sum_congr rfl fun M _ => key M, sum_add_distrib, sum_add_distrib, ← sum_mul, hu,
    sum_ite_eq', sum_ite_eq']
  simp; ring

omit [Fintype C] in
/-- **The random form over points, for `ū ≥ 0`.** For marks of sum `1` that vanish on the points
of the classes with `ū_r ≤ 0`, `G_k^rand` of `Q` read on all labels is its one-point part plus
its part over ordered pairs. -/
theorem grand_eq0 (S : System C ι) (k : ℕ) (Q : C × Bool → C × Bool → ℝ) (x : ι → E4)
    (u : ι → ℝ) (hu : ∑ i, u i = 1) (hz : ∀ i, ¬ 0 < S.h (S.cls i) → u i = 0) :
    S.Grand k (fun l l' => Q l.1 l'.1) x u =
      ∑ i, (u i * Q (S.cls i, true) (S.cls i, true)
          + (1 - u i) * Q (S.cls i, false) (S.cls i, false))
          * D4Packing.Engine.Zk k (inner ℝ (x i) (x i))
        + sum2 (fun i j => (u i * Q (S.cls i, true) (S.cls j, false)
          + u j * Q (S.cls i, false) (S.cls j, true)
          + (1 - u i - u j) * Q (S.cls i, false) (S.cls j, false))
          * D4Packing.Engine.Zk k (inner ℝ (x i) (x j))) := by
  unfold System.Grand
  have hl : ∀ M (hM : 0 < S.h (S.cls M)) i, (S.lab M hM i).1 = lab0 S.cls M i := by
    intro M hM i
    by_cases h : i = M
    · subst h; simp [System.lab, System.marked, lab0]
    · simp [System.lab, System.plain, lab0, h]
  have h1 : ∀ M, (if hM : 0 < S.h (S.cls M) then
      u M * ∑ i, ∑ j, Q (S.lab M hM i).1 (S.lab M hM j).1 *
        D4Packing.Engine.Zk k (inner ℝ (x i) (x j))
      else 0) = ∑ i, ∑ j, u M * Q (lab0 S.cls M i) (lab0 S.cls M j)
        * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) := by
    intro M
    by_cases hM : 0 < S.h (S.cls M)
    · simp only [hM, ↓reduceDIte, hl M hM]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    · simp [hM, hz M hM]
  rw [sum_congr rfl fun M _ => h1 M, sum_comm]
  have h2 : ∀ i, ∑ M, ∑ j, u M * Q (lab0 S.cls M i) (lab0 S.cls M j)
      * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) =
      ∑ j, (∑ M, u M * Q (lab0 S.cls M i) (lab0 S.cls M j))
        * D4Packing.Engine.Zk k (inner ℝ (x i) (x j)) := by
    intro i
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
  rw [sum_congr rfl fun i _ => h2 i, sum_sum_eq_diag_add]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_lab0_diag S.cls Q u hu i]
  · unfold sum2
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    dsimp only
    rw [sum_lab0_off S.cls Q u hu (Ne.symm (ne_of_mem_erase hj))]

omit [Fintype C] [Fintype ι] in
/-- `ω_α = om` for every mark bound (at `ū_r = 0` both are `1` for `α = 0`). -/
theorem omega_eq0 (S : System C ι) (r : C) (u : ι → ℝ) (α : Fin 2) (i : ι) :
    D4Packing.Engine.omega S.h r u α i = om S α r (u i) := by
  unfold D4Packing.Engine.omega om
  by_cases h : S.h r = 0 <;> simp [h]

namespace FormData

variable (fd : FormData C)

/-- **`Υ` over points, for `ū ≥ 0`.** For unit vectors and marks of sum `1` that vanish where
`ū ≤ 0`, `Υ` is the sum of its one-point, pair and triple parts. -/
theorem ups_eq0 (S : System C ι) (x : ι → E4) (hx : ∀ i, ‖x i‖ = 1)
    (u : ι → ℝ) (hu : ∑ i, u i = 1) (hz : ∀ i, ¬ 0 < S.h (S.cls i) → u i = 0) :
    fd.ups S x u = ∑ i, fd.G1 S (S.cls i) (u i)
      + sum2 (fun i j => fd.G2 S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j))
      + sum3 (at3 S (fd.G3 S) x u) := by
  have hxx : ∀ i, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  have hQ : ∀ k, S.Grand k (fd.Qm S k) x u = _ := fun k =>
    grand_eq0 S k (fun a b => (fd.Q k a b : ℝ)) x u hu hz
  rw [ups_eq_sum]
  simp_rw [hQ, rootA_eq S, hxx, D4Packing.Engine.Zk_one, mul_one,
    Hk_diag, omega_eq0 S, sum_add_distrib, sum2_finset_sum, sum3_finset_sum]
  rw [sum_comm (s := range fd.K)]
  have h3 : (sum3 fun i j l => ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r),
      if S.cls i = r then om S α r (u i) *
        (qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ fd.Fm α r k *ᵥ
          qv (fd.deg α r) k (S.cls l) (inner ℝ (x i) (x l)) *
            D4Packing.Engine.Hk k (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l))
              (inner ℝ (x j) (x l))) else 0) = sum3 (at3 S (fd.G3 S) x u) := by
    congr 1; funext i j l
    unfold at3 G3
    refine sum_congr rfl fun α _ => ?_
    rw [collapse]
    simp only [qFq]
  have h2 : (sum2 fun i j => ∑ k ∈ range fd.K,
      (u i * (fd.Q (k + 1) (S.cls i, true) (S.cls j, false) : ℝ) +
        u j * (fd.Q (k + 1) (S.cls i, false) (S.cls j, true) : ℝ) +
        (1 - u i - u j) * (fd.Q (k + 1) (S.cls i, false) (S.cls j, false) : ℝ)) *
          D4Packing.Engine.Zk (k + 1) (inner ℝ (x i) (x j))) +
      (sum2 fun i j => ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r),
        if S.cls i = r then om S α r (u i) *
          (2 * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ fd.Fm α r k *ᵥ
              qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j))) +
            qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) ⬝ᵥ fd.Fm α r k *ᵥ
              qv (fd.deg α r) k (S.cls j) (inner ℝ (x i) (x j)) *
                (1 - inner ℝ (x i) (x j) ^ 2) ^ k) else 0) =
      sum2 (fun i j => fd.G2 S (S.cls i) (S.cls j) (inner ℝ (x i) (x j)) (u i) (u j)) := by
    rw [← sum2_add]
    congr 1; funext i j
    unfold G2
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      ring
    · refine sum_congr rfl fun α _ => ?_
      rw [collapse]
      simp only [eFq, qFq]
  have hr1 : ∀ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
      om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
        fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
      ∑ i, ∑ k ∈ range (fd.nr α (S.cls i)),
        (if k = 0 then om S α (S.cls i) (u i) * fd.F α (S.cls i) 0 none none else 0) := by
    intro α
    have : ∀ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
        om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
          fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
        ∑ i, ∑ k ∈ range (fd.nr α r), (if S.cls i = r then
          (if k = 0 then om S α r (u i) * fd.F α r 0 none none else 0) else 0) := by
      intro r; rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [eFe]; split_ifs <;> simp
    rw [sum_congr rfl fun r _ => this r, sum_comm]
    exact sum_congr rfl fun i _ => collapse (S.cls i) (fd.nr α) _
  have h1 : (∑ y, ∑ k ∈ range fd.K,
      u y * (fd.Q (k + 1) (S.cls y, true) (S.cls y, true) : ℝ) +
      ∑ k ∈ range fd.K, ∑ i, (1 - u i) * (fd.Q (k + 1) (S.cls i, false) (S.cls i, false) : ℝ))
      + ∑ α : Fin 2, ∑ r, ∑ k ∈ range (fd.nr α r), ∑ i, (if S.cls i = r then
        om S α r (u i) * (D4Packing.Engine.eA (D := fd.deg α r) (k := k) (fun _ => 1) ⬝ᵥ
          fd.Fm α r k *ᵥ D4Packing.Engine.eA (fun _ => 1)) else 0) =
      ∑ i, fd.G1 S (S.cls i) (u i) := by
    rw [sum_congr rfl fun α _ => hr1 α, sum_comm (s := range fd.K),
      sum_comm (s := univ (α := Fin 2)), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold G1
    rw [← sum_add_distrib]
  rw [← h1, ← h2, ← h3]; ring

/-- **`Υ` is a certificate, for `ū ≥ 0`**, when its matrices are positive semidefinite and the
classes with `ū_r ≤ 0` have no forms of state `α = 1`. -/
theorem isCertificateF0 (S : System C ι) (hnr : ∀ r, ¬ 0 < S.h r → fd.nr 1 r = 0)
    (hQ : ∀ k < fd.K, (fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fd.nr α r → (fd.Fm α r k).PosSemidef) :
    D4Packing.MarkedExplicit.IsCertificateF S (fd.ups S) := by
  refine ⟨fd.terms S, fun t ht => ?_, fun x u => rfl⟩
  unfold terms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hk' := List.mem_range.mp hk
    exact D4Packing.MarkedExplicit.IsTermF.globalRand (k + 1) (by omega) _
      ((hQ k hk').submatrix fun l : S.Lab => l.1)
  · obtain ⟨α, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hk' := List.mem_range.mp hk
    refine D4Packing.MarkedExplicit.IsTermF.rootA r α (fun hα => ?_) k _ _ (hF α r k hk') _
    subst hα
    by_contra hr
    exact absurd hk' (by rw [hnr r hr]; exact Nat.not_lt_zero _)

end FormData

/-- **The identity (4.3) for a certificate given by data, for `ū ≥ 0`.** -/
theorem rowIdentity_of0 (S : System C ι) (fd : FormData C) (M : MoveData C)
    (Dp : C × C → Set (ℝ × ℝ × ℝ)) (Lp : C × C → ℝ)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) (c : ℝ)
    (hnn : ∀ r, 0 ≤ S.h r)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fd.G1 S q 0)
    (hS : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fd.G1 S q 1 - fd.G1 S q 0 + M.lam) :
    D4Packing.MarkedExplicit.RowIdentity S (fd.ups S) c (pairRows S fd M Dp Lp)
      (tripleRows S fd M Dt Lt) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun x u hx hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    exact hP p hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    exact hT t ht
  obtain ⟨hu0, hu1⟩ := hu
  have hz : ∀ i, ¬ 0 < S.h (S.cls i) → u i = 0 := fun i hi =>
    hu0 i (le_antisymm (not_lt.mp hi) (hnn _))
  rw [fd.ups_eq0 S x hx u hu1 hz]
  unfold pairRows tripleRows
  rw [List.map_map, List.map_map]
  have eP : ∀ p : C × C, S.pairMean ⟨p.1, p.2, fun y a b => mainP S (fd.G2 S) p.1 p.2 y a b
      + M.movP p y a b, Dp p, Lp p⟩ x u = meanP S (mainP S (fd.G2 S) p.1 p.2) p.1 p.2 x u
        + meanP S (M.movP p) p.1 p.2 x u := fun p => meanP_add S _ _ _ _ x u
  have eT : ∀ t : C × C × C, S.tripleMean ⟨t.1, t.2.1, t.2.2, fun X Y Z A B D =>
      mainT S (fd.G3 S) t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D, Dt t, Lt t⟩ x u =
        meanT S (mainT S (fd.G3 S) t.1 t.2.1 t.2.2) t.1 t.2.1 t.2.2 x u
        + meanT S (M.movT S t) t.1 t.2.1 t.2.2 x u := fun t => meanT_add S _ _ _ _ _ x u
  simp only [Function.comp_def]
  rw [List.map_congr_left fun p _ => eP p, List.map_congr_left fun t _ => eT t, list_sum_add,
    list_sum_add, sum_meanP_main S (fd.G2 S) M.ps hWP x u, sum_meanT_main S (fd.G3 S) M.ts hWT x u]
  have hmov := moved_total M S x u hP hT hside hW hu1
  have hG1 : ∑ i, fd.G1 S (S.cls i) (u i) = ∑ q, ncl S.cls q * fd.G1 S q 0
      + ∑ q, ucl S.cls u q * (fd.G1 S q 1 - fd.G1 S q 0) := by
    simp_rw [fd.G1_affine S _ (u _)]
    rw [sum_add_distrib, sum_cls S.cls (fun q => fd.G1 S q 0),
      sum_cls_u S.cls u (fun q => fd.G1 S q 1 - fd.G1 S q 0)]
  have hq : ∀ q, (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
      ucl S.cls u q * (fd.G1 S q 1 - fd.G1 S q 0) + M.lam * ucl S.cls u q := by
    intro q
    by_cases hn : ncl S.cls q = 0
    · rw [ucl_eq_zero S.cls u q hn]; simp
    · have e : (shC M q - mgC M q) * (ucl S.cls u q / ncl S.cls q) =
          (shC M q - mgC M q) / ncl S.cls q * ucl S.cls u q := by ring
      rw [e, hS q hn]
      ring
  rw [sum_congr rfl fun q _ => hq q, sum_add_distrib, ← mul_sum, sum_ucl, hu1] at hmov
  linear_combination hG1 - hmov - hc

/-- **`MarkedData` for a certificate given by data, for `ū ≥ 0`**: `markedData_of` with
`0 ≤ ū_r` in place of `0 < ū_r`, when the classes with `ū_r = 0` have no forms of state `1`. -/
theorem markedData_of0 (S : System C ι) (hS : S.MarksOK) (fd : FormData C) (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (c : ℝ)
    (hnn : ∀ r, 0 ≤ S.h r) (hnr : ∀ r, ¬ 0 < S.h r → fd.nr 1 r = 0)
    (hQ : ∀ k < fd.K, (fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fd.nr α r → (fd.Fm α r k).PosSemidef)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fd.G1 S q 0)
    (hS1 : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fd.G1 S q 1 - fd.G1 S q 0 + M.lam)
    (hR : RowsBounded (pairRows S fd M (pairD S.h cap) Lp) (tripleRows S fd M (tripleD S.h cap) Lt))
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    MarkedData S (fd.ups S) c (pairRows S fd M (pairD S.h cap) Lp)
      (tripleRows S fd M (tripleD S.h cap) Lt) := by
  refine ⟨fd.isCertificateF0 S hnr hQ hF,
    rowIdentity_of0 S fd M _ Lp _ Lt c hnn hP hT hWP hWT hside hW hc hS1,
    domainsContain_of S hS fd M cap Lp Lt hβ, hR, ?_⟩
  unfold BoundNegative pairRows tripleRows
  simpa only [List.map_map, Function.comp_def] using hN

end D4Packing.MarkedBridge
