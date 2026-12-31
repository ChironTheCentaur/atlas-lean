/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensJetSign3D

/-!
# Jets at the sphere: symmetry and tangential vanishing (`BR-NL` rung `A1b-T`, part 1)

Tools for the induction of br-nl/a1/A1B_PAPER.md that turns the sign step (`LensJetSign3D`)
into the vanishing of every jet of `q = G - g₁` on `S_R`:

* `iteratedFDeriv_comp_perm_of_contDiffOn`: the iterated derivatives of a `C^∞` map on an open
  set are symmetric. Mathlib has this only for analytic maps (`ContDiffAt.iteratedFDeriv_comp_perm`,
  smoothness `ω`); here it follows from the symmetry of second derivatives
  (`ContDiffAt.isSymmSndFDerivAt`) by induction over transpositions.
* `iteratedDeriv_line`, `line_taylor`: derivatives along a line, and Taylor's bound with the
  first `k` line derivatives zero.
* `fderiv_tangent_eq_zero`: a map vanishing on `S_R` has zero derivative along `T_p S_R`.
* `multilinear_eq_zero_of_normal`: a symmetric multilinear map that vanishes when its first
  argument is tangent, and at `(n, …, n)`, is zero. So the `k`-jet of `q` at `p ∈ S_R` is fixed
  by its pure normal part once the lower jets vanish on `S_R`.

Not new mathematics.
-/

open Set Filter Topology Equiv
open scoped ContDiff Nat

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensJetFlat3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensEnergyComparison3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.LensJetSign3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Symmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {U : Set E}

lemma contDiffAt_iteratedFDeriv_of_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (m : ℕ)
    {x : E} (hx : x ∈ U) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m f) x :=
  (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by simp)

lemma contDiffAt_iteratedFDeriv_apply (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (m : ℕ)
    {x : E} (hx : x ∈ U) (w : Fin m → E) :
    ContDiffAt ℝ ∞ (fun y => iteratedFDeriv ℝ m f y w) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F w).contDiff.contDiffAt.comp x
    (contDiffAt_iteratedFDeriv_of_contDiffOn hU hf m hx)

lemma iteratedFDeriv_succ_eq_fderiv_apply (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {m : ℕ}
    {x : E} (hx : x ∈ U) (v : Fin (m + 1) → E) :
    iteratedFDeriv ℝ (m + 1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (Fin.tail v)) x (v 0) :=
  ((contDiffAt_iteratedFDeriv_of_contDiffOn hU hf m hx).differentiableAt
    (by simp)).iteratedFDeriv_succ_apply_left'

/-- **Symmetry of the iterated derivatives of a `C^∞` map on an open set.** Mathlib has this for
analytic maps (`ContDiffAt.iteratedFDeriv_comp_perm`, `ω`); here it is proved for `C^∞` from the
symmetry of second derivatives, by induction over transpositions. -/
theorem iteratedFDeriv_comp_perm_of_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (n : ℕ), ∀ x ∈ U, ∀ (v : Fin n → E) (σ : Perm (Fin n)),
      iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  intro n
  induction n with
  | zero => intro x _ v σ; congr 1; funext i; exact i.elim0
  | succ m ih =>
    intro x hx v σ
    -- P σ : invariance at every point of U
    let P : Perm (Fin (m + 1)) → Prop := fun σ =>
      ∀ x ∈ U, ∀ v : Fin (m + 1) → E, iteratedFDeriv ℝ (m + 1) f x (v ∘ σ) =
        iteratedFDeriv ℝ (m + 1) f x v
    -- lifted swaps: both indices nonzero
    have hlift : ∀ i j : Fin m, P (swap i.succ j.succ) := by
      intro i j x hx v
      rw [iteratedFDeriv_succ_eq_fderiv_apply hU hf hx,
        iteratedFDeriv_succ_eq_fderiv_apply hU hf hx]
      have h0 : (v ∘ swap i.succ j.succ) 0 = v 0 := by
        simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      have ht : Fin.tail (v ∘ swap i.succ j.succ) = Fin.tail v ∘ swap i j := by
        funext k
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        rw [swap_apply_def, swap_apply_def]
        split_ifs <;> simp_all [Fin.succ_inj]
      rw [h0, ht]
      have hev : (fun y => iteratedFDeriv ℝ m f y (Fin.tail v ∘ swap i j)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ m f y (Fin.tail v) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _ _
      rw [hev.fderiv_eq]
    -- composition
    have hmul : ∀ σ τ, P σ → P τ → P (σ * τ) := fun σ τ hσ hτ x hx v => by
      have : v ∘ ⇑(σ * τ) = (v ∘ σ) ∘ τ := by funext i; simp
      rw [this, hτ x hx, hσ x hx]
    rcases m with _ | k
    · have : σ = 1 := by ext i; simp [Fin.fin_one_eq_zero]
      subst this; rfl
    -- swap 0 1
    have h01 : P (swap 0 1) := by
      intro x hx v
      have hrep : ∀ u : Fin (k + 2) → E, iteratedFDeriv ℝ (k + 2) f x u =
          fderiv ℝ (fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u)))) x
            (u 0) (u 1) := by
        intro u
        rw [iteratedFDeriv_succ_eq_fderiv_apply hU hf hx]
        have hev : (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail u)) =ᶠ[𝓝 x]
            fun y => fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u))) y (u 1) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
            iteratedFDeriv_succ_eq_fderiv_apply hU hf hy (Fin.tail u)
        rw [hev.fderiv_eq]
        have hd : DifferentiableAt ℝ
            (fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u)))) x :=
          ((contDiffAt_iteratedFDeriv_apply hU hf k hx _).fderiv_right (m := 1)
            (by simp)).differentiableAt (by simp)
        rw [fderiv_clm_apply hd (differentiableAt_const _)]
        simp
      have htt : Fin.tail (Fin.tail (v ∘ swap 0 1)) = Fin.tail (Fin.tail v) := by
        funext i
        simp only [Fin.tail, Function.comp_apply]
        rw [swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
      rw [hrep, hrep, htt]
      have hs := (contDiffAt_iteratedFDeriv_apply hU hf k hx
        (Fin.tail (Fin.tail v))).isSymmSndFDerivAt (by simp)
      simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
      exact hs _ _
    have hswap : ∀ a b : Fin (k + 2), P (swap a b) := by
      have h0j : ∀ j : Fin (k + 1), P (swap 0 j.succ) := by
        intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact h01
        · have e : swap (0 : Fin (k + 2)) j'.succ.succ =
              swap 1 j'.succ.succ * swap 0 1 * swap 1 j'.succ.succ := by
            rw [swap_mul_swap_mul_swap (by simp) (Fin.succ_ne_zero _).symm, swap_comm]
          rw [e]
          have hl : P (swap 1 j'.succ.succ) := hlift 0 j'.succ
          exact hmul _ _ (hmul _ _ hl h01) hl
      intro a b
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rw [swap_self]; exact fun x _ v => rfl
        · exact h0j b'
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rw [swap_comm]; exact h0j a'
        · exact hlift a' b'
    have hall : ∀ τ, P τ := fun τ =>
      Perm.swap_induction_on τ (fun x _ v => rfl) fun τ a b _ hτ => hmul _ _ (hswap a b) hτ
    exact hall σ x hx v

lemma isOpen_line_preimage (hU : IsOpen U) (z ν : E) : IsOpen {s : ℝ | z + s • ν ∈ U} :=
  hU.preimage (continuous_const.add (continuous_id.smul continuous_const))

lemma iteratedDeriv_line (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (z ν : E) :
    ∀ j : ℕ, ∀ s : ℝ, z + s • ν ∈ U →
      iteratedDeriv j (fun s => f (z + s • ν)) s =
        iteratedFDeriv ℝ j f (z + s • ν) (fun _ => ν) := by
  intro j
  induction j with
  | zero => intro s _; simp
  | succ j ih =>
    intro s hs
    have heq : iteratedDeriv j (fun s => f (z + s • ν)) =ᶠ[𝓝 s]
        fun s => iteratedFDeriv ℝ j f (z + s • ν) (fun _ => ν) :=
      Filter.eventually_of_mem ((isOpen_line_preimage hU z ν).mem_nhds hs) fun t ht => ih t ht
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hline : HasDerivAt (fun s : ℝ => z + s • ν) ν s := by
      simpa using ((hasDerivAt_id s).smul_const ν).const_add z
    have hd := (contDiffAt_iteratedFDeriv_apply hU hf j hs (fun _ => ν)).differentiableAt
      (by simp)
    have h2 := (hd.hasFDerivAt.comp_hasDerivAt s hline).deriv
    simp only [Function.comp_def] at h2
    rw [h2, iteratedFDeriv_succ_eq_fderiv_apply hU hf hs]
    rfl

lemma line_taylor (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {z ν : E} {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hseg : ∀ s ∈ Icc (0 : ℝ) δ, z + s • ν ∈ U)
    (hlow : ∀ j < k, iteratedFDeriv ℝ j f z (fun _ => ν) = 0)
    (hC : ∀ s ∈ Icc (0 : ℝ) δ, ‖iteratedFDeriv ℝ (k + 1) f (z + s • ν) (fun _ => ν)‖ ≤ C) :
    ‖f (z + δ • ν) - (δ ^ k / k !) • iteratedFDeriv ℝ k f z (fun _ => ν)‖ ≤
      C * δ ^ (k + 1) := by
  set r : ℝ → F := fun s => f (z + s • ν) with hr_def
  have hS := isOpen_line_preimage hU z ν
  have hr : ContDiffOn ℝ ∞ r {s | z + s • ν ∈ U} :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun s hs => hs
  have hu : UniqueDiffOn ℝ (Icc 0 δ) := uniqueDiffOn_Icc hδ
  have hwithin : ∀ j : ℕ, ∀ s ∈ Icc 0 δ, iteratedDerivWithin j r (Icc 0 δ) s =
      iteratedFDeriv ℝ j f (z + s • ν) (fun _ => ν) := by
    intro j s hs
    have hat : ContDiffAt ℝ j r s :=
      (hr.contDiffAt (hS.mem_nhds (hseg s hs))).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hat hs, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_line hU hf z ν j s (hseg s hs)]
  have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hδm : δ ∈ Icc 0 δ := ⟨hδ.le, le_rfl⟩
  have hT := taylor_mean_remainder_bound (n := k) (C := C)
    ((hr.mono fun s hs => hseg s hs).of_le (by exact_mod_cast le_top)) hδm
    (fun y hy => by rw [hwithin _ y hy]; exact hC y hy)
  have htay : taylorWithinEval r k (Icc 0 δ) 0 δ =
      (δ ^ k / k !) • iteratedFDeriv ℝ k f z (fun _ => ν) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, hwithin k 0 h0]
    · simp [div_eq_inv_mul]
    · intro j hj
      rw [hwithin j 0 h0]
      simp [hlow j (Finset.mem_range.1 hj)]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  rw [htay, sub_zero] at hT
  calc _ ≤ C * δ ^ (k + 1) / k ! := hT
    _ ≤ C * δ ^ (k + 1) :=
      div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero)

end Symmetry

/-- **Tangential derivatives vanish on the sphere**: if `ψ` is differentiable at `p ∈ S_R` and
vanishes on `S_R`, then `Dψ(p) t = 0` for `t ⊥ p`. Curve `s ↦ cos s • p + sin s • w` in `S_R`. -/
lemma fderiv_tangent_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : 𝔼 → F}
    {R : ℝ} (hR : 0 < R) (hψ0 : ∀ z : 𝔼, ‖z‖ = R → ψ z = 0) {p t : 𝔼} (hp : ‖p‖ = R)
    (ht : inner ℝ t p = 0) (hd : DifferentiableAt ℝ ψ p) : fderiv ℝ ψ p t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set w : 𝔼 := (R / ‖t‖) • t with hw
  have hwp : inner ℝ p w = 0 := by
    rw [hw, inner_smul_right, real_inner_comm, ht, mul_zero]
  have hwn : ‖w‖ = R := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  let c : ℝ → 𝔼 := fun s => Real.cos s • p + Real.sin s • w
  have hc : ∀ s, ‖c s‖ = R := by
    intro s
    have h2 : ‖c s‖ ^ 2 = R ^ 2 := by
      simp only [c]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hwp, norm_smul, norm_smul,
        hp, hwn, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [RCLike.conj_to_real, mul_zero, add_zero]
      nlinarith [Real.cos_sq_add_sin_sq s, sq_abs (Real.cos s), sq_abs (Real.sin s)]
    have := norm_nonneg (c s)
    nlinarith
  have hc0 : c 0 = p := by simp [c]
  have hcd : HasDerivAt c w 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const p
    have h2 := (Real.hasDerivAt_sin 0).smul_const w
    have h3 := h1.add h2
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h3
    exact h3
  have hcomp : HasDerivAt (ψ ∘ c) (fderiv ℝ ψ p w) 0 := by
    have := (hc0 ▸ hd).hasFDerivAt.comp_hasDerivAt 0 hcd
    rwa [hc0] at this
  have hzero : HasDerivAt (ψ ∘ c) 0 0 := by
    have : (ψ ∘ c) = fun _ => (0 : F) := funext fun s => hψ0 _ (hc s)
    rw [this]; exact hasDerivAt_const _ _
  have hw0 : fderiv ℝ ψ p w = 0 := hcomp.unique hzero
  have : t = (‖t‖ / R) • w := by
    rw [hw, smul_smul]; field_simp; simp
  rw [this, map_smul, hw0, smul_zero]

/-- A symmetric multilinear map that vanishes as soon as its first argument is orthogonal to the
unit vector `n`, and vanishes at `(n, …, n)`, is zero. -/
lemma multilinear_eq_zero_of_normal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => 𝔼) F)
    (hsym : ∀ (v : Fin (k + 1) → 𝔼) (σ : Perm (Fin (k + 1))), M (v ∘ σ) = M v)
    {n : 𝔼} (hn : ‖n‖ = 1) (htan : ∀ v : Fin (k + 1) → 𝔼, inner ℝ (v 0) n = 0 → M v = 0)
    (hnn : M (fun _ => n) = 0) : M = 0 := by
  have hnn' : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have slot : ∀ (v : Fin (k + 1) → 𝔼) (i : Fin (k + 1)),
      M v = inner ℝ (v i) n • M (Function.update v i n) := by
    intro v i
    set σ := swap (0 : Fin (k + 1)) i
    set u := v ∘ σ
    have hu0 : u 0 = v i := by simp [u, σ]
    set α : ℝ := inner ℝ (u 0) n
    set t : 𝔼 := u 0 - α • n
    have htn : inner ℝ t n = 0 := by
      simp only [t, inner_sub_left, inner_smul_left, hnn', RCLike.conj_to_real, α]; ring
    have hdec : u 0 = α • n + t := by simp [t]
    have hupd : Function.update u 0 n = Function.update v i n ∘ σ := by
      funext j
      simp only [Function.comp_apply, u]
      by_cases hj : j = 0
      · subst hj; simp [σ]
      · have : σ j ≠ i := by
          intro h; apply hj
          have := congrArg σ h
          simpa [σ, swap_apply_self] using this
        rw [Function.update_of_ne hj, Function.update_of_ne this]
        rfl
    calc M v = M u := (hsym v σ).symm
      _ = M (Function.update u 0 (α • n + t)) := by rw [← hdec, Function.update_eq_self]
      _ = α • M (Function.update u 0 n) + M (Function.update u 0 t) := by
          rw [M.map_update_add, M.map_update_smul]
      _ = α • M (Function.update u 0 n) := by
          rw [htan (Function.update u 0 t) (by simpa using htn), add_zero]
      _ = inner ℝ (v i) n • M (Function.update v i n) := by
          rw [hupd, hsym, ← hu0]
  ext v
  have key : ∀ s : Finset (Fin (k + 1)), M v =
      (∏ i ∈ s, (inner ℝ (v i) n : ℝ)) • M (fun j => if j ∈ s then n else v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h := slot (fun j => if j ∈ s then n else v j) i
      have e1 : (if i ∈ s then n else v i) = v i := by simp [hi]
      have e2 : Function.update (fun j => if j ∈ s then n else v j) i n =
          fun j => if j ∈ insert i s then n else v j := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; simp [Finset.mem_insert, hj]
      rw [e1, e2] at h
      rw [ih, h, smul_smul, Finset.prod_insert hi, mul_comm]
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  rw [this, hnn, smul_zero]
  rfl

/-- A symmetric bilinear form vanishing on tangent pairs `(t, t)`, `t ⊥ p`, and on the row of a
vector `N` transversal to `p^⊥`, is zero. -/
lemma bilin_eq_zero_of_row (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a) {p N : 𝔼}
    (hN : inner ℝ N p ≠ 0) (hrow : ∀ w, B N w = 0)
    (htt : ∀ t, inner ℝ t p = 0 → B t t = 0) : B = 0 := by
  have hdec : ∀ a : 𝔼, ∃ α : ℝ, ∃ t : 𝔼, inner ℝ t p = 0 ∧ a = α • N + t := by
    intro a
    refine ⟨inner ℝ a p / inner ℝ N p, a - (inner ℝ a p / inner ℝ N p) • N, ?_, by abel⟩
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, div_mul_cancel₀ _ hN, sub_self]
  have hpol : ∀ s t : 𝔼, inner ℝ s p = 0 → inner ℝ t p = 0 → B s t = 0 := by
    intro s t hs ht
    have h := htt (s + t) (by rw [inner_add_left, hs, ht, add_zero])
    simp only [map_add, add_apply, htt s hs, htt t ht, hsym t s] at h
    linarith
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  obtain ⟨α, s, hs, rfl⟩ := hdec a
  obtain ⟨β, t, ht, rfl⟩ := hdec b
  have hNs : B s N = 0 := by rw [hsym]; exact hrow s
  simp only [map_add, map_smul, add_apply, smul_apply,
    hrow, hNs, hpol s t hs ht, smul_zero, add_zero, zero_apply,
    smul_eq_mul, mul_zero]

section Forms

variable {U : Set 𝔼} {q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ}

/-- Evaluation `Q ↦ Q a b` as a continuous linear functional. -/
noncomputable def evalAB (a b : 𝔼) : (𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ) a)

lemma evalAB_apply (a b : 𝔼) (Q : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ) : evalAB a b Q = Q a b := rfl

/-- Derivatives of a field of symmetric forms are symmetric forms. -/
lemma iteratedFDeriv_form_symm (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    (hs : ∀ y a b, q y a b = q y b a) {x : 𝔼} (hx : x ∈ U) (j : ℕ) (m : Fin j → 𝔼) (a b : 𝔼) :
    iteratedFDeriv ℝ j q x m a b = iteratedFDeriv ℝ j q x m b a := by
  have hat := hq.contDiffAt (hU.mem_nhds hx)
  have e : ∀ a b : 𝔼, iteratedFDeriv ℝ j (evalAB a b ∘ q) x m = iteratedFDeriv ℝ j q x m a b :=
    fun a b => by
      rw [(evalAB a b).iteratedFDeriv_comp_left hat (i := j) (by exact_mod_cast le_top)]
      rfl
  have hfun : evalAB a b ∘ q = evalAB b a ∘ q := funext fun y => hs y a b
  rw [← e, hfun, e]

/-- Taylor along the radius for a field of forms whose first `k` derivatives vanish on `S_R`. -/
lemma form_taylor (hU : IsOpen U) {R K : ℝ} (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hq : ContDiffOn ℝ ∞ q U) {k : ℕ}
    (hK : ∀ y ∈ Metric.closedBall (0 : 𝔼) R, ‖iteratedFDeriv ℝ (k + 1) q y‖ ≤ K)
    (H : ∀ j < k, ∀ p : 𝔼, ‖p‖ = R → iteratedFDeriv ℝ j q p = 0)
    {z : 𝔼} (hz : ‖z‖ ≤ R) (hz0 : 0 < ‖z‖) (v w : 𝔼) :
    |q z v w - ((R - ‖z‖) ^ k / k !) *
        iteratedFDeriv ℝ k q ((R / ‖z‖) • z) (fun _ => -(‖z‖⁻¹ • z)) v w| ≤
      K * (R - ‖z‖) ^ (k + 1) * ‖v‖ * ‖w‖ := by
  set δ := R - ‖z‖ with hδ_def
  set ν : 𝔼 := -(‖z‖⁻¹ • z) with hν
  set z₀ : 𝔼 := (R / ‖z‖) • z with hz₀
  have hzne : ‖z‖ ≠ 0 := hz0.ne'
  have hR : 0 < R := hz0.trans_le hz
  have hline : ∀ s : ℝ, z₀ + s • ν = ((R - s) / ‖z‖) • z := by
    intro s
    simp only [hz₀, hν, smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    congr 1; field_simp
  have hnorm : ∀ s : ℝ, s ≤ R → ‖z₀ + s • ν‖ = R - s := by
    intro s hs
    rw [hline, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (R - s) / ‖z‖)]
    field_simp
  have hz₀R : ‖z₀‖ = R := by simpa using hnorm 0 hR.le
  have hδz : z₀ + δ • ν = z := by
    rw [hline]; simp only [hδ_def, sub_sub_cancel]; rw [div_self hzne, one_smul]
  have hνn : ‖ν‖ = 1 := by
    rw [hν, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzne]
  rcases (sub_nonneg.2 hz).eq_or_lt with hδ0 | hδ0
  · -- on the sphere
    have hzR : ‖z‖ = R := by linarith
    have hδ' : δ = 0 := hδ0.symm
    rw [hδ']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : z₀ = z := by rw [hz₀, hzR, div_self hR.ne', one_smul]
      simp [this]
    · have h0 := H 0 hk z hzR
      rw [iteratedFDeriv_zero_eq_comp] at h0
      have hz' : q z = 0 := by
        have := congrArg (fun T => T (fun _ : Fin 0 => (0 : 𝔼))) h0
        simpa using this
      simp [hz', zero_pow hk.ne']
  have hseg : ∀ s ∈ Icc (0 : ℝ) δ, z₀ + s • ν ∈ Metric.closedBall (0 : 𝔼) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right, hnorm s (by linarith [hs.2, hz0.le])]
    linarith [hs.1]
  have hT := line_taylor (f := q) (z := z₀) (ν := ν) (C := K) hU hq hδ0
    (fun s hs => hRU (hseg s hs)) (fun j hj => by rw [H j hj z₀ hz₀R]; rfl)
    (fun s hs => by
      refine ((iteratedFDeriv ℝ (k + 1) q (z₀ + s • ν)).le_opNorm _).trans ?_
      simp only [hνn, Finset.prod_const_one, mul_one]
      exact hK _ (hseg s hs))
  rw [hδz] at hT
  have h2 := ((q z - (δ ^ k / k !) • iteratedFDeriv ℝ k q z₀ (fun _ => ν)).le_opNorm₂ v w)
  simp only [sub_apply, smul_apply, smul_eq_mul] at h2
  rw [← Real.norm_eq_abs]
  refine h2.trans ?_
  gcongr

/-- The signed normal derivative `D^k q (R z/‖z‖) (ν, …, ν) v v`, `ν = -z/‖z‖`, is continuous
at points of `S_R`. -/
lemma continuousAt_normalJet (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U) {R : ℝ} (k : ℕ)
    {p₀ u : 𝔼} (hp₀ : ‖p₀‖ = R) (hR : 0 < R) (hp₀U : p₀ ∈ U) :
    ContinuousAt (fun x : 𝔼 × 𝔼 => iteratedFDeriv ℝ k q ((R / ‖x.1‖) • x.1)
      (fun _ => -(‖x.1‖⁻¹ • x.1)) x.2 x.2) (p₀, u) := by
  have hne : ‖p₀‖ ≠ 0 := by rw [hp₀]; exact hR.ne'
  have hn : ContinuousAt (fun x : 𝔼 × 𝔼 => ‖x.1‖) (p₀, u) := continuous_fst.norm.continuousAt
  have hg : ContinuousAt (fun x : 𝔼 × 𝔼 => (R / ‖x.1‖) • x.1) (p₀, u) :=
    (continuousAt_const.div hn hne).smul continuous_fst.continuousAt
  have hgp : (R / ‖(p₀, u).1‖) • (p₀, u).1 = p₀ := by
    simp [hp₀, div_self hR.ne']
  have hD : ContinuousAt (fun x : 𝔼 × 𝔼 => iteratedFDeriv ℝ k q ((R / ‖x.1‖) • x.1)) (p₀, u) :=
    ContinuousAt.comp_of_eq (contDiffAt_iteratedFDeriv_of_contDiffOn hU hq k hp₀U).continuousAt
      hg hgp
  have hν : ContinuousAt (fun x : 𝔼 × 𝔼 => fun _ : Fin k => -(‖x.1‖⁻¹ • x.1)) (p₀, u) :=
    continuousAt_pi.2 fun _ => ((hn.inv₀ hne).smul continuous_fst.continuousAt).neg
  have hM := continuous_eval.continuousAt.comp (hD.prodMk hν)
  exact (hM.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt

lemma exists_jet_bound (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U) {R : ℝ}
    (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U) (j : ℕ) :
    ∃ K : ℝ, ∀ y ∈ Metric.closedBall (0 : 𝔼) R, ‖iteratedFDeriv ℝ j q y‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : 𝔼) R).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ j q) fun y hy =>
      (contDiffAt_iteratedFDeriv_of_contDiffOn hU hq j (hRU hy)).continuousAt.continuousWithinAt
  exact ⟨K, fun y hy => by simpa using hK y hy⟩

end Forms

section Pairs

variable {U : Set 𝔼}

/-- **Tangent pairs.** If the first `k` derivatives of `q = G - g₁` vanish on `S_R`, the `k`-th
normal derivative of `q` vanishes on `(u, u)` for `g₁`-unit tangent `u`: otherwise `q` has a
definite sign `≈ ± m d^k` at depth `d` near `(p₀, u)`, contradicting `sign_step_pos/neg`. -/
theorem normalJet_tangent_zero {g₁ G : Form3D} {Dg₁ DG : DForm3D} {r₀ R c₁ cG T₀ : ℝ} {k : ℕ}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₁ R) (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G cG R) (hconv : BoundaryStrictlyConvex G DG R)
    (hT₀ : 0 < T₀) (hlens : SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀)
    (hshort : ShortChords g₁ Dg₁ r₀ R)
    (H : ∀ j < k, ∀ p : 𝔼, ‖p‖ = R → iteratedFDeriv ℝ j (fun z => G z - g₁ z) p = 0)
    {p₀ u : 𝔼} (hp₀ : ‖p₀‖ = R) (hR : 0 < R) (hu : inner ℝ u p₀ = 0) (hu1 : g₁ p₀ u u = 1) :
    iteratedFDeriv ℝ k (fun z => G z - g₁ z) p₀ (fun _ => -(‖p₀‖⁻¹ • p₀)) u u = 0 := by
  set q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun z => G z - g₁ z with hq_def
  have hq : ContDiffOn ℝ ∞ q U := hG.sub hg₁
  have hp₀U : p₀ ∈ U := hRU (by simp [hp₀])
  set Φ : 𝔼 × 𝔼 → ℝ := fun x => iteratedFDeriv ℝ k q ((R / ‖x.1‖) • x.1)
    (fun _ => -(‖x.1‖⁻¹ • x.1)) x.2 x.2 with hΦ
  have hΦc : ContinuousAt Φ (p₀, u) := continuousAt_normalJet hU hq k hp₀ hR hp₀U
  have hΦ0 : Φ (p₀, u) = iteratedFDeriv ℝ k q p₀ (fun _ => -(‖p₀‖⁻¹ • p₀)) u u := by
    simp [hΦ, hp₀, div_self hR.ne']
  rw [← hΦ0]
  by_contra hβ
  set β := Φ (p₀, u)
  obtain ⟨K, hK⟩ := exists_jet_bound hU hq hRU (k + 1)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp [hR.le]))
  obtain ⟨ε, hε, hεΦ⟩ := Metric.continuousAt_iff.1 hΦc (|β| / 2) (by positivity)
  set ρ := min ε (min (R / 2) 1) with hρ_def
  have hρ : 0 < ρ := lt_min hε (lt_min (by linarith) one_pos)
  set C := K * (‖u‖ + 1) ^ 2
  -- the Taylor estimate at `(z, v)` near `(p₀, u)`
  have hTay : ∀ z : 𝔼, ‖z‖ ≤ R → ‖z - p₀‖ < ρ → ∀ v : 𝔼, ‖v - u‖ < ρ →
      |(G z v v - g₁ z v v) - ((R - ‖z‖) ^ k / k !) * Φ (z, v)| ≤ C * (R - ‖z‖) ^ (k + 1) ∧
        |Φ (z, v) - β| < |β| / 2 := by
    intro z hz hzp v hv
    have hzR2 : R / 2 < ‖z‖ := by
      have := norm_sub_norm_le p₀ z
      rw [hp₀, norm_sub_rev] at this
      linarith [hzp.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
    have hz0 : 0 < ‖z‖ := by linarith
    have hvn : ‖v‖ ≤ ‖u‖ + 1 := by
      have := norm_le_insert' v u
      linarith [hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    have h1 := form_taylor hU hRU hq hK H hz hz0 v v
    have hqz : q z v v = G z v v - g₁ z v v := by simp [hq_def]
    rw [hqz] at h1
    refine ⟨h1.trans ?_, ?_⟩
    · have hd : 0 ≤ R - ‖z‖ := by linarith
      calc K * (R - ‖z‖) ^ (k + 1) * ‖v‖ * ‖v‖
          = K * (R - ‖z‖) ^ (k + 1) * (‖v‖ * ‖v‖) := by ring
        _ ≤ K * (R - ‖z‖) ^ (k + 1) * ((‖u‖ + 1) * (‖u‖ + 1)) := by
          gcongr
        _ = C * (R - ‖z‖) ^ (k + 1) := by ring
    · have hdist : dist (z, v) (p₀, u) < ε := by
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
        exact ⟨hzp.trans_le (min_le_left _ _), hv.trans_le (min_le_left _ _)⟩
      have := hεΦ hdist
      rwa [Real.dist_eq] at this
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · -- negative: `q ≤ -m d^k + C d^(k+1)`, against convexity for `g₁`
    refine sign_step_neg (m := -β / 2 / k !) (C := C) (k := k) hU hRU hg₁ hs₁ hd₁ hc₁ hG hsG hdG
      hcG hT₀ hlens hshort hconv₁ hp₀ hu hu1 (by apply div_pos <;> linarith) hρ ?_
    intro z hz hzp v hv
    obtain ⟨h1, h2⟩ := hTay z hz hzp v hv
    rw [abs_of_neg hneg] at h2
    have hΦle : Φ (z, v) ≤ β / 2 := by linarith [(abs_lt.1 h2).2]
    have hd : 0 ≤ (R - ‖z‖) ^ k / k ! := div_nonneg (pow_nonneg (by linarith) _) hfac.le
    have := (abs_le.1 h1).2
    have hm : (R - ‖z‖) ^ k / k ! * Φ (z, v) ≤ (R - ‖z‖) ^ k / k ! * (β / 2) :=
      mul_le_mul_of_nonneg_left hΦle hd
    have he : -(-β / 2 / k ! * (R - ‖z‖) ^ k) = (R - ‖z‖) ^ k / k ! * (β / 2) := by ring
    rw [he]; linarith
  · refine sign_step_pos (m := β / 2 / k !) (C := C) (k := k) hU hRU hg₁ hs₁ hd₁ hc₁ hG hsG hdG
      hcG hT₀ hlens hshort hconv hp₀ hu hu1 (by apply div_pos <;> linarith) hρ ?_
    intro z hz hzp v hv
    obtain ⟨h1, h2⟩ := hTay z hz hzp v hv
    rw [abs_of_pos hpos] at h2
    have hΦle : β / 2 ≤ Φ (z, v) := by linarith [(abs_lt.1 h2).1]
    have hd : 0 ≤ (R - ‖z‖) ^ k / k ! := div_nonneg (pow_nonneg (by linarith) _) hfac.le
    have := (abs_le.1 h1).1
    have hm : (R - ‖z‖) ^ k / k ! * (β / 2) ≤ (R - ‖z‖) ^ k / k ! * Φ (z, v) :=
      mul_le_mul_of_nonneg_left hΦle hd
    have he : β / 2 / k ! * (R - ‖z‖) ^ k = (R - ‖z‖) ^ k / k ! * (β / 2) := by ring
    rw [he]; linarith

end Pairs

section Row

variable {U : Set 𝔼} {q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ}

/-- **The gauge row.** If `q (z) (N₁ z) · = 0` on a collar `R - c ≤ ‖z‖ ≤ R` and the first `k`
derivatives of `q` vanish on `S_R`, the `k`-th normal derivative of `q` at `p ∈ S_R` kills
`N₁ p` in its first slot (`N₁` continuous at `p`). -/
theorem normalJet_row_zero (hU : IsOpen U) {R c : ℝ} (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hq : ContDiffOn ℝ ∞ q U) {k : ℕ}
    (H : ∀ j < k, ∀ p : 𝔼, ‖p‖ = R → iteratedFDeriv ℝ j q p = 0)
    {N₁ : 𝔼 → 𝔼} (hc : 0 < c)
    (hgauge : ∀ z : 𝔼, R - c ≤ ‖z‖ → ‖z‖ ≤ R → ∀ w : 𝔼, q z (N₁ z) w = 0)
    {p : 𝔼} (hp : ‖p‖ = R) (hR : 0 < R) (hN : ContinuousAt N₁ p) (w : 𝔼) :
    iteratedFDeriv ℝ k q p (fun _ => -(‖p‖⁻¹ • p)) (N₁ p) w = 0 := by
  set ν : 𝔼 := -(‖p‖⁻¹ • p) with hν
  set A := iteratedFDeriv ℝ k q p (fun _ => ν)
  have hpne : ‖p‖ ≠ 0 := by rw [hp]; exact hR.ne'
  have hνn : ‖ν‖ = 1 := by
    rw [hν, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpne]
  have hline : ∀ s : ℝ, p + s • ν = ((R - s) / R) • p := by
    intro s
    simp only [hν, hp, smul_neg, smul_smul, ← sub_eq_add_neg]
    rw [show ((R - s) / R) • p = (1 - s * R⁻¹) • p by congr 1; field_simp, sub_smul, one_smul]
  have hnorm : ∀ s : ℝ, s ≤ R → ‖p + s • ν‖ = R - s := by
    intro s hs
    rw [hline, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hR.le), hp]
    field_simp
  obtain ⟨K, hK⟩ := exists_jet_bound hU hq hRU (k + 1)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp [hR.le]))
  -- Taylor along the inward radius
  have hTay : ∀ δ : ℝ, 0 < δ → δ ≤ R → δ ≤ c → |A (N₁ (p + δ • ν)) w| * (δ ^ k / k !) ≤
      K * δ ^ (k + 1) * ‖N₁ (p + δ • ν)‖ * ‖w‖ := by
    intro δ hδ hδR hδc
    have hseg : ∀ s ∈ Icc (0 : ℝ) δ, p + s • ν ∈ Metric.closedBall (0 : 𝔼) R := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right, hnorm s (hs.2.trans hδR)]
      linarith [hs.1]
    have hT := line_taylor (f := q) (z := p) (ν := ν) (C := K) hU hq hδ
      (fun s hs => hRU (hseg s hs)) (fun j hj => by rw [H j hj p hp]; rfl)
      (fun s hs => by
        refine ((iteratedFDeriv ℝ (k + 1) q (p + s • ν)).le_opNorm _).trans ?_
        simp only [hνn, Finset.prod_const_one, mul_one]
        exact hK _ (hseg s hs))
    have h2 := ((q (p + δ • ν) - (δ ^ k / k !) • A).le_opNorm₂ (N₁ (p + δ • ν)) w)
    have hz0 : q (p + δ • ν) (N₁ (p + δ • ν)) w = 0 :=
      hgauge _ (by rw [hnorm δ hδR]; linarith) (by rw [hnorm δ hδR]; linarith) w
    simp only [sub_apply, smul_apply, smul_eq_mul, hz0, zero_sub, norm_neg, norm_mul,
      Real.norm_eq_abs] at h2
    have hpos : 0 ≤ δ ^ k / k ! := by positivity
    rw [abs_of_nonneg hpos] at h2
    calc |A (N₁ (p + δ • ν)) w| * (δ ^ k / k !) = δ ^ k / k ! * |A (N₁ (p + δ • ν)) w| := by
          ring
      _ ≤ _ := h2
      _ ≤ K * δ ^ (k + 1) * ‖N₁ (p + δ • ν)‖ * ‖w‖ := by gcongr
  by_contra ha
  set a := A (N₁ p) w
  have hapos : 0 < |a| := abs_pos.2 ha
  -- continuity of `δ ↦ A (N₁ (p + δ ν)) w` and of `‖N₁ (p + δ ν)‖` at `0`
  have hcl : ContinuousAt (fun δ : ℝ => p + δ • ν) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hN0 : ContinuousAt (fun δ : ℝ => N₁ (p + δ • ν)) 0 :=
    ContinuousAt.comp_of_eq hN hcl (by simp)
  have hf : ContinuousAt (fun δ : ℝ => A (N₁ (p + δ • ν)) w) 0 :=
    ((A.continuous.continuousAt.comp hN0).clm_apply continuousAt_const)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1 hf (|a| / 2) (by positivity)
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.continuousAt_iff.1 hN0 1 one_pos
  set M := (k ! : ℝ) * K * (‖N₁ p‖ + 1) * ‖w‖
  have hM0 : 0 ≤ M := by positivity
  set δ := min (min (min ε₁ ε₂ / 2) (min c R)) (|a| / (4 * (M + 1))) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (lt_min hc hR)) (by positivity)
  have hδε : |δ| < min ε₁ ε₂ := by
    rw [abs_of_pos hδ]
    have h3 : δ ≤ min ε₁ ε₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [lt_min hε₁ hε₂]
  have hδR : δ ≤ R := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd0 : dist δ 0 < ε₁ := by
    rw [Real.dist_eq, sub_zero]; exact hδε.trans_le (min_le_left _ _)
  have hd0' : dist δ 0 < ε₂ := by
    rw [Real.dist_eq, sub_zero]; exact hδε.trans_le (min_le_right _ _)
  have hfa := h₁ hd0
  have hNb := h₂ hd0'
  simp only [zero_smul, add_zero] at hfa hNb
  rw [Real.dist_eq] at hfa
  rw [dist_eq_norm] at hNb
  have hfbig : |a| / 2 < |A (N₁ (p + δ • ν)) w| := by
    have := abs_sub_abs_le_abs_sub a (A (N₁ (p + δ • ν)) w)
    rw [abs_sub_comm] at this
    linarith
  have hNle : ‖N₁ (p + δ • ν)‖ ≤ ‖N₁ p‖ + 1 := by
    have := norm_le_insert' (N₁ (p + δ • ν)) (N₁ p)
    linarith
  have hδc : δ ≤ c := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT := hTay δ hδ hδR hδc
  have hfac : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  have hdk : 0 < δ ^ k / k ! := by positivity
  -- `|f δ| ≤ M δ`
  have hsmall : |A (N₁ (p + δ • ν)) w| ≤ M * δ := by
    have e : K * δ ^ (k + 1) * ‖N₁ (p + δ • ν)‖ * ‖w‖ =
        (δ ^ k / k !) * ((k ! : ℝ) * K * ‖N₁ (p + δ • ν)‖ * ‖w‖ * δ) := by
      field_simp; ring
    rw [e, mul_comm] at hT
    have := le_of_mul_le_mul_left hT hdk
    refine this.trans ?_
    simp only [M]
    gcongr
  have hMδ : M * δ ≤ |a| / 4 := by
    have h4 : δ ≤ |a| / (4 * (M + 1)) := min_le_right _ _
    calc M * δ ≤ (M + 1) * δ := by nlinarith
      _ ≤ (M + 1) * (|a| / (4 * (M + 1))) := by gcongr
      _ = |a| / 4 := by field_simp
  linarith

end Row

section Induction

variable {U : Set 𝔼}

/-- **All jets of `q = G - g₁` vanish on `S_R`** (strong induction on the order). Order `0` is
`G = g₁` on `S_R`; at order `k + 1` the jet is fixed by its pure normal part `B`
(`multilinear_eq_zero_of_normal`, tangential slots vanish by the induction hypothesis), and
`B = 0` needs BOTH the lens data (tangent pairs, `normalJet_tangent_zero`) and the gauge
(the `N₁` row, `normalJet_row_zero`), joined by transversality of `N₁`. -/
theorem jets_vanish {g₁ G : Form3D} {Dg₁ DG : DForm3D} {r₀ R c₁ cG c T₀ : ℝ} {N₁ : 𝔼 → 𝔼}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U) (hR : 0 < R)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₁ R) (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G cG R) (hconv : BoundaryStrictlyConvex G DG R)
    (hT₀ : 0 < T₀) (hlens : SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀)
    (hshort : ShortChords g₁ Dg₁ r₀ R)
    (hS : ∀ z : 𝔼, ‖z‖ = R → G z = g₁ z) (hc : 0 < c)
    (hgauge : ∀ z : 𝔼, R - c ≤ ‖z‖ → ‖z‖ ≤ R → ∀ w : 𝔼, (G z - g₁ z) (N₁ z) w = 0)
    (hNc : ∀ p : 𝔼, ‖p‖ = R → ContinuousAt N₁ p)
    (hNt : ∀ p : 𝔼, ‖p‖ = R → inner ℝ (N₁ p) p ≠ 0) :
    ∀ k : ℕ, ∀ p : 𝔼, ‖p‖ = R → iteratedFDeriv ℝ k (fun z => G z - g₁ z) p = 0 := by
  set q : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := fun z => G z - g₁ z with hq_def
  have hq : ContDiffOn ℝ ∞ q U := hG.sub hg₁
  have hqs : ∀ y a b, q y a b = q y b a := fun y a b => by
    simp only [hq_def, sub_apply]; rw [hsG y a b, hs₁ y a b]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro p hp
  have hpU : p ∈ U := hRU (by simp [hp])
  rcases k with _ | j
  · ext m
    simp [iteratedFDeriv_zero_apply, hq_def, hS p hp]
  have hpne : ‖p‖ ≠ 0 := by rw [hp]; exact hR.ne'
  set n : 𝔼 := -(‖p‖⁻¹ • p) with hn
  have hnn : ‖n‖ = 1 := by
    rw [hn, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpne]
  have hperp : ∀ t : 𝔼, inner ℝ t n = 0 → inner ℝ t p = 0 := by
    intro t ht
    rw [hn, inner_neg_right, inner_smul_right, neg_eq_zero, mul_eq_zero] at ht
    exact ht.resolve_left (inv_ne_zero hpne)
  refine multilinear_eq_zero_of_normal _ (fun v σ =>
    iteratedFDeriv_comp_perm_of_contDiffOn hU hq (j + 1) p hpU v σ) hnn ?_ ?_
  · -- tangential first slot
    intro v hv
    rw [iteratedFDeriv_succ_eq_fderiv_apply hU hq hpU]
    refine fderiv_tangent_eq_zero hR (fun z hz => ?_) hp (hperp _ hv)
      ((contDiffAt_iteratedFDeriv_apply hU hq j hpU _).differentiableAt (by simp))
    rw [IH j (Nat.lt_succ_self j) z hz]; rfl
  · -- the pure normal part `B`
    set B := iteratedFDeriv ℝ (j + 1) q p (fun _ => n)
    have H : ∀ i < j + 1, ∀ p : 𝔼, ‖p‖ = R → iteratedFDeriv ℝ i q p = 0 := IH
    refine bilin_eq_zero_of_row B (fun a b => iteratedFDeriv_form_symm hU hq hqs hpU _ _ a b)
      (hNt p hp) (fun w => normalJet_row_zero hU hRU hq H hc hgauge hp hR (hNc p hp) w) ?_
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    have hpos : 0 < g₁ p t t :=
      lt_of_lt_of_le (mul_pos hc₁.1 (pow_pos (norm_pos_iff.2 ht0) 2)) (hc₁.2 p hp.le t)
    set s := Real.sqrt (g₁ p t t)
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hu1 : g₁ p (s⁻¹ • t) (s⁻¹ • t) = 1 := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hu : inner ℝ (s⁻¹ • t) p = 0 := by rw [inner_smul_left, ht, mul_zero]
    have h0 := normalJet_tangent_zero hU hRU hg₁ hs₁ hd₁ hc₁ hconv₁ hG hsG hdG hcG hconv hT₀ hlens
      hshort H hp hR hu hu1
    have e : B t t = s ^ 2 * B (s⁻¹ • t) (s⁻¹ • t) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp
    rw [e, h0, mul_zero]

end Induction

/-- At `R = 0` there are no short chords (a unit-speed curve cannot stay at `0`). -/
lemma no_shortChords_zero {g₁ : Form3D} {Dg₁ : DForm3D} {r₀ c₁ : ℝ}
    (hc₁ : CoerciveOnBall g₁ c₁ 0) (hshort : ShortChords g₁ Dg₁ r₀ 0) : False := by
  set e : 𝔼 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hpos : 0 < g₁ 0 e e :=
    lt_of_lt_of_le (by rw [he]; simpa using hc₁.1) (hc₁.2 0 (by simp) e)
  set s := Real.sqrt (g₁ 0 e e)
  have hu1 : g₁ 0 (s⁻¹ • e) (s⁻¹ • e) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨γ, γ', γ'', T, hγ, -⟩ := hshort 0 (s⁻¹ • e) (by simp) (by simp) hu1 1 one_pos
  have hT : -T < T := by linarith [hγ.hτ]
  have h0 : ∀ t ∈ Icc (-T) T, γ t = 0 := fun t ht =>
    norm_le_zero_iff.1 (hγ.in_shell t ht).2
  have hmem : -T ∈ Icc (-T) T := ⟨le_rfl, hT.le⟩
  have hd0 : HasDerivWithinAt γ 0 (Icc (-T) T) (-T) :=
    (hasDerivWithinAt_const (-T) (Icc (-T) T) (0 : 𝔼)).congr (fun t ht => h0 t ht) (h0 _ hmem)
  have hv : γ' (-T) = 0 :=
    ((uniqueDiffOn_Icc hT) _ hmem).eq_deriv _ (hγ.hasDeriv_γ _ hmem) hd0
  have := hγ.unit _ hmem
  rw [hv] at this
  simp at this

/-- **(A1b) `JetsFromLensStatement`, from short chords.** `ShortChords` is A1a-2
(`shortChords_of_convex`, draft #1739); with it, every jet of `G` on `S_R` is that of `g₁`. -/
theorem jetsFromLens {g₁ : Form3D} {Dg₁ : DForm3D} {N₁ : 𝔼 → 𝔼} {r₀ R : ℝ}
    (hshort : ShortChords g₁ Dg₁ r₀ R) : JetsFromLensStatement g₁ Dg₁ N₁ r₀ R := by
  intro c₁ hg₁ hs₁ hc₁ hconv₁ hd₁ _ U₁ hU₁ hSU₁ hN₁ hNt G DG c₀ c U hc hU hRU hG hsG hcG hdG
    hgauge hS hconv ⟨T₀, hT₀, hlens⟩ k z hz
  rcases lt_trichotomy R 0 with hR | hR | hR
  · exact absurd hz (by linarith [norm_nonneg z])
  · subst hR; exact (no_shortChords_zero hc₁ hshort).elim
  have hNc : ∀ p : 𝔼, ‖p‖ = R → ContinuousAt N₁ p := fun p hp =>
    hN₁.continuousOn.continuousAt (hU₁.mem_nhds (hSU₁ (by simp [hp])))
  have hgauge' : ∀ z : 𝔼, R - c ≤ ‖z‖ → ‖z‖ ≤ R → ∀ w : 𝔼, (G z - g₁ z) (N₁ z) w = 0 :=
    fun z h1 h2 w => hgauge z ⟨by linarith, h2⟩ w
  have h := jets_vanish hU hRU hR hg₁.contDiffOn hs₁ (fun x _ a b => hd₁ x a b) hc₁ hconv₁ hG hsG
    hdG hcG hconv hT₀ hlens hshort hS hc hgauge' hNc hNt k z hz
  have hzU : z ∈ U := hRU (by simp [hz])
  have hGz : ContDiffAt ℝ k G z :=
    (hG.contDiffAt (hU.mem_nhds hzU)).of_le (by exact_mod_cast le_top)
  have hgz : ContDiffAt ℝ k g₁ z := hg₁.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [show (fun z => G z - g₁ z) = G - g₁ from rfl, iteratedFDeriv_sub_apply hGz hgz] at h
  exact sub_eq_zero.1 h

end MathlibExt.Analysis.Scattering.LensJetFlat3D
