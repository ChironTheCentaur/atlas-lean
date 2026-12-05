/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment

/-!
# The two random-current cores of the 4D headline (P35-C18b)

#151 proved the exact shell lower bound `dce_shell_lower` from `DoubleCurrentSourceMono`
(`P^{A,B}[F] ≥ P^{A,∅}[F]` for every trace-increasing `F`). That Prop is **false**: on the
4-vertex diamond `{01, 12, 23, 03, 02}` with couplings `(0.7839, 2.9418, 3.5285, 0.6811, 0.1494)`,
`A = ∅`, `B = {0,2}` and `F = {the trace contains a cycle}`, the per-edge closed forms give
`P^{∅,∅}[F] = 0.658420 > P^{∅,02}[F] = 0.646688` (checked here in exact closed form, float64).

This file replaces it by two statements about connection events only, each an instance of the
false Prop (`connMono1_of_sourceMono`, `shellPairSourceMono_of_sourceMono`) and each with no
violation in exact enumeration:

* `ConnMono1`: `Z^{A,∅}[a ↔ b] Z(B) ≤ Z^{A,B}[a ↔ b] Z(∅)` for all `A, B, a, b`;
* `ShellPairSourceMono`: (M1) for the shell event only,
  `G(u,x₂) Z^{x₁u,∅}[u ↔_S v ∧ v ↔_T x₁] ≤ Z^{x₁u,ux₂}[u ↔_S v ∧ v ↔_T x₁]`.

## Proved here

* (M2) `dce_connIn_ge_of_connMono`: `Z(A ∆ ab) Z₀ G_S(a,b) ≤ Z^{A,∅}[a ↔_S b]` from `ConnMono1`
  (applied to the coupling `J|S`, where `↔_S` is plain connection).
* `dce_shell_lower_of_cores`: #151's exact shell lower bound from the two Props, and its
  universal form `ShellLowerCore` (`shellLowerCore_of_cores`), the Core 1 interface of P35-C18a.
* 0-Prop instances: `shellPairSourceMono_univ` (`S = T = univ`, from P35-C12c's
  cluster-of-`v` bound) and `connMono1_reRooted` (`A = x₁u`, `B = ux₂`, `(a,b) = (u,v)`).
* Core 2 interface: `K3Perm6Bound C₃`, with `k3Perm6Bound_one_of_clusterSlack` (#149's
  `K3ClusterSlack` gives `C₃ = 1`), monotonicity in `C₃` and the 0-Prop diagonals `v = u`, `w = u`.

## Not proved (why)

`ConnMono1` with general sources is the whole of (M2): splitting the current at `S`
(`dce_eq_sum_inSum_outSum`) produces arbitrary inside source sets `X, Y`, and the needed
inequality is `ConnMono1` on `J|S` for each pair. The cluster argument behind P35-C12c
(condition on the cluster of `b`, factor with `⟨σ_B⟩_{J|S}`, Griffiths II) needs the added
sources to avoid that cluster; with sources inside it the per-cluster ratio exceeds `⟨σ_B⟩`
(one edge, `B` its ends: ratio `coth`). The pointwise single-current form
(`P^X[a ↮ b in m ∪ H] ≤ P^∅[a ↮ b in m ∪ H]` for fixed `H`) fails numerically (`2e-3`,
diamond), so the double current must be averaged. `ShellPairSourceMono` has the same obstacle
on clusters containing `u`. `K3Perm6Bound` for any `C₃` needs the `k = 2` slack to be
nearly monotone under removing the cluster of `w`; no constant makes this free.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ### The named statements -/

open Classical in
/-- **Named Prop (P35-C18b): source monotonicity of a double-current connection.** On every
finite ferromagnetic graph, for all source sets `A, B` and vertices `a, b`,
`Z^{A,∅}[a ↔ b] · Z(B) ≤ Z^{A,B}[a ↔ b] · Z(∅)`, i.e. `P^{A,B}[a ↔ b] ≥ P^{A,∅}[a ↔ b]`. -/
def ConnMono1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (A B : Finset W) (a b : W),
      doubleCurrentEventSum H β J A ∅ (fun m => CurrentConnected H m a b) *
          currentSum H β J B ≤
        doubleCurrentEventSum H β J A B (fun m => CurrentConnected H m a b) *
          currentSum H β J ∅

open Classical in
/-- **Named Prop (P35-C18b): (M1) for the shell event.** On every finite ferromagnetic graph,
`G(u,x₂) Z^{x₁u,∅}[u ↔_S v ∧ v ↔_T x₁] ≤ Z^{x₁u,ux₂}[u ↔_S v ∧ v ↔_T x₁]`. -/
def ShellPairSourceMono : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (S T : Finset W) (x₁ u v x₂ : W),
      twoPt H β J u x₂ * doubleCurrentEventSum H β J (pairSrc x₁ u) ∅
          (fun m => ConnIn H S m u v ∧ ConnIn H T m v x₁) ≤
        doubleCurrentEventSum H β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => ConnIn H S m u v ∧ ConnIn H T m v x₁)

open Classical in
/-- **Core 1 (the statement of #151's `dce_shell_lower`, on every finite ferromagnetic graph):**
`Z^{x₁u,ux₂}[u ↔_S v ∧ v ↔_T x₁]
  ≥ Z₀² G(u,x₂) (G(x₁,v)G(u,v) - G(x₁,v)(G - G_S)(u,v) - (G - G_T)(x₁,v) G(u,v))`. -/
def ShellLowerCore : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (S T : Finset W) (x₁ u v x₂ : W),
      (currentSum H β J ∅) ^ 2 * twoPt H β J u x₂ *
          (twoPt H β J x₁ v * twoPt H β J u v -
            twoPt H β J x₁ v * (twoPt H β J u v - twoPt H β (couplingIn J S) u v) -
            (twoPt H β J x₁ v - twoPt H β (couplingIn J T) x₁ v) * twoPt H β J u v) ≤
        doubleCurrentEventSum H β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => ConnIn H S m u v ∧ ConnIn H T m v x₁)

open Classical in
/-- **Core 2 (P35-C18b): the `k = 3` six-permutation bound with constant `C₃`.** On every finite
ferromagnetic graph,
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ C₃ Z₀² Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`. -/
def K3Perm6Bound (C₃ : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ x y u v w : W,
      doubleCurrentEventSum H β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected H m u v ∧ CurrentConnected H m u w) ≤
        C₃ * (currentSum H β J ∅ ^ 2 * mpPerm6 H β J x y u v w)

/-! ### Both Props are instances of #151's (false) Prop -/

open Classical in
/-- `ConnMono1` is the instance `F = {a ↔ b}` of `DoubleCurrentSourceMono`. -/
theorem connMono1_of_sourceMono (hSM : DoubleCurrentSourceMono) : ConnMono1 := by
  intro W _ _ H _ β J hβ hJ A B a b
  exact hSM W H β J hβ hJ A B _ fun m m' h hc => connected_mono_trace H h hc

open Classical in
/-- `ShellPairSourceMono` is the instance `B = ux₂`, `F` = shell event of
`DoubleCurrentSourceMono`. -/
theorem shellPairSourceMono_of_sourceMono (hSM : DoubleCurrentSourceMono) :
    ShellPairSourceMono := by
  intro W _ _ H _ β J hβ hJ S T x₁ u v x₂
  exact dce_sourceMono_pairSrc H hSM hβ hJ (pairSrc x₁ u) u x₂ _
    (traceMonotone_and (connIn_traceMonotone H S u v) (connIn_traceMonotone H T v x₁))

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### (M2) from `ConnMono1` -/

open Classical in
/-- Under `J|S`, the event `a ↔_S b` has the same sum as `a ↔ b`. -/
lemma dce_couplingIn_connIn_eq (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (a b : V) :
    doubleCurrentEventSum G β (couplingIn J S) X Y (fun m => ConnIn G S m a b) =
      doubleCurrentEventSum G β (couplingIn J S) X Y (fun m => CurrentConnected G m a b) :=
  dce_couplingIn_congr G β J S X Y _ _ fun m hm => by
    unfold ConnIn
    refine currentConnected_congr_edges G (fun e he => ?_) a b
    unfold restrictCurrent
    by_cases hin : edgeInside S e
    · rw [ite_eq_left hin]
    · rw [ite_eq_right hin, hm e he hin]

open Classical in
/-- **(M2) from `ConnMono1` (any finite ferromagnetic graph, any `S`, `A`, `a`, `b`):**
`Z(A ∆ ab) Z(∅) G_S(a,b) ≤ Z^{A,∅}[a ↔_S b]`, `G_S = ⟨σ_aσ_b⟩_{J|S}`. Same route as #151's
`dce_connIn_ge`; the only use of the hypothesis is `ConnMono1` on the coupling `J|S`. -/
theorem dce_connIn_ge_of_connMono (hCM : ConnMono1) {β : ℝ} (hβ : 0 ≤ β)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) (a b : V) :
    currentSum G β J (A ∆ pairSrc a b) * currentSum G β J ∅ * twoPt G β (couplingIn J S) a b ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G S m a b) := by
  have hJS := couplingIn_nonneg_sm G hJ S
  have HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (ConnIn G S m a b ↔ ConnIn G S m' a b) := fun m m' h => by
    unfold ConnIn
    refine currentConnected_congr_edges G (fun e he => ?_) a b
    unfold restrictCurrent
    by_cases hin : edgeInside S e
    · rw [ite_eq_left hin, ite_eq_left hin]; exact h e he hin
    · rw [ite_eq_right hin, ite_eq_right hin]
  set ZS := currentSum G β (couplingIn J S) with hZS
  have hZS0 : 0 < ZS ∅ := currentSum_empty_pos G β _
  have hconn : ∀ X, doubleCurrentEventSum G β (couplingIn J S) X ∅ (fun m => ConnIn G S m a b) =
      ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) := fun X => by
    rw [dce_couplingIn_connIn_eq G β J S X ∅ a b]
    exact dce_conn_eq_ws G β (couplingIn J S) X a b
  have hsplit := dce_eq_sum_inSum_outSum G β J S A ∅ _ HF
  -- the only use of the hypothesis: `ConnMono1` for the coupling `J|S`
  have hmono : ∀ X Y, doubleCurrentEventSum G β (couplingIn J S) X ∅
        (fun m => ConnIn G S m a b) * ZS Y ≤
      doubleCurrentEventSum G β (couplingIn J S) X Y (fun m => ConnIn G S m a b) * ZS ∅ :=
    fun X Y => by
      rw [dce_couplingIn_connIn_eq G β J S X ∅ a b, dce_couplingIn_connIn_eq G β J S X Y a b]
      exact hCM V G β (couplingIn J S) hβ hJS X Y a b
  have hout := outSum_nonneg G hβ hJ S
  have hlow : (∑ X : Finset V, ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) *
        outSum G β J S (A ∆ X)) * currentSum G β J ∅ ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G S m a b) * ZS ∅ := by
    rw [hsplit, currentSum_eq_sum_split G hβ hJ S ∅, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    rw [← dce_couplingIn_eq_inSum G β J S X Y _ HF, ← hconn X]
    have h1 := hmono X Y
    have h2 := mul_nonneg (hout (A ∆ X)) (hout (∅ ∆ Y))
    rw [empty_symmDiff_sm] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have hre : ∑ X : Finset V, ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ X) =
      currentSum G β J (A ∆ pairSrc a b) := by
    rw [currentSum_eq_sum_split G hβ hJ S (A ∆ pairSrc a b)]
    let σ : Finset V ≃ Finset V :=
      (symmDiff_left_involutive (pairSrc a b)).toPerm _
    refine Fintype.sum_equiv σ _ _ fun X => ?_
    change ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ X) =
      ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ pairSrc a b ∆ (X ∆ pairSrc a b))
    congr 2
    rw [symmDiff_comm X, ← symmDiff_assoc, symmDiff_assoc A, symmDiff_self, symmDiff_bot]
  have hT : twoPt G β (couplingIn J S) a b = ZS (pairSrc a b) / ZS ∅ := by
    unfold twoPt; rw [current_representation]
  rw [hT]
  have e : (∑ X : Finset V, ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) *
      outSum G β J S (A ∆ X)) = ZS (pairSrc a b) * currentSum G β J (A ∆ pairSrc a b) := by
    rw [← hre, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [e] at hlow
  rw [mul_div_assoc', div_le_iff₀ hZS0]
  linarith [hlow]

/-! ### Core 1 from the two Props -/

open Classical in
/-- **Exact finite-graph shell lower bound from `ConnMono1` and `ShellPairSourceMono`:**
`Z^{x₁u, ux₂}[u ↔_S v ∧ v ↔_T x₁]
  ≥ Z₀² G(u,x₂) (G(x₁,v)G(u,v) - G(x₁,v)(G - G_S)(u,v) - (G - G_T)(x₁,v) G(u,v))`.
Proof as #151: (M1) drops `ux₂`, Bonferroni, the exact `Z^{x₁u,∅}[u ↔ v]`, and (M2) twice. -/
theorem dce_shell_lower_of_cores (hCM : ConnMono1) (hM1 : ShellPairSourceMono) {β : ℝ}
    (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S T : Finset V)
    (x₁ u v x₂ : V) :
    (currentSum G β J ∅) ^ 2 * twoPt G β J u x₂ *
        (twoPt G β J x₁ v * twoPt G β J u v -
          twoPt G β J x₁ v * (twoPt G β J u v - twoPt G β (couplingIn J S) u v) -
          (twoPt G β J x₁ v - twoPt G β (couplingIn J T) x₁ v) * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G S m u v ∧ ConnIn G T m v x₁) := by
  set Z := currentSum G β J ∅ with hZ
  have hM := hM1 V G β J hβ hJ S T x₁ u v x₂
  have hB := dce_bonferroni_pairSrc G hβ hJ x₁ u ∅ (fun m => ConnIn G S m u v)
    (fun m => ConnIn G T m v x₁) (fun m => CurrentConnected G m u v)
    (fun m _ h => connIn_imp_conn G h)
    (fun m hxu h => CurrentConnected.trans G (CurrentConnected.symm G hxu)
      (CurrentConnected.symm G (connIn_imp_conn G h)))
  have h1 := dce_connIn_ge_of_connMono G hCM hβ hJ S (pairSrc x₁ u) u v
  have h2 := dce_connIn_ge_of_connMono G hCM hβ hJ T (pairSrc x₁ u) v x₁
  have h3 := dce_conn_eq_ws G β J (pairSrc x₁ u) u v
  have e1 : pairSrc x₁ u ∆ pairSrc u v = pairSrc x₁ v := by
    rw [pairSrc_comm x₁ u, pairSrc_symmDiff_pairSrc]
  have e2 : pairSrc x₁ u ∆ pairSrc v x₁ = pairSrc u v := by
    rw [pairSrc_comm v x₁, pairSrc_symmDiff_pairSrc]
  rw [e1, currentSum_pairSrc_eq_sm] at h1
  rw [e2, currentSum_pairSrc_eq_sm, twoPt_comm_fm G β (couplingIn J T) v x₁] at h2
  rw [e1, currentSum_pairSrc_eq_sm, currentSum_pairSrc_eq_sm] at h3
  have hux := twoPt_nonneg_fm G hβ hJ u x₂
  have hlow : Z ^ 2 * (twoPt G β J x₁ v * twoPt G β (couplingIn J S) u v +
        twoPt G β J u v * twoPt G β (couplingIn J T) x₁ v -
        twoPt G β J x₁ v * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
        (fun m => ConnIn G S m u v ∧ ConnIn G T m v x₁) := by
    nlinarith [hB, h1, h2, h3]
  calc _ = twoPt G β J u x₂ * (Z ^ 2 * (twoPt G β J x₁ v * twoPt G β (couplingIn J S) u v +
        twoPt G β J u v * twoPt G β (couplingIn J T) x₁ v -
        twoPt G β J x₁ v * twoPt G β J u v)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlow hux).trans hM

end FiniteGraph

/-- **Core 1 from the two Props.** -/
theorem shellLowerCore_of_cores (hCM : ConnMono1) (hM1 : ShellPairSourceMono) :
    ShellLowerCore := by
  intro W _ _ H _ β J hβ hJ S T x₁ u v x₂
  exact dce_shell_lower_of_cores H hCM hM1 hβ hJ S T x₁ u v x₂

/-- Core 1 is also implied by #151's (false) Prop: the two hypotheses are no stronger. -/
theorem shellLowerCore_of_sourceMono (hSM : DoubleCurrentSourceMono) : ShellLowerCore := by
  intro W _ _ H _ β J hβ hJ S T x₁ u v x₂
  exact dce_shell_lower H hSM hβ hJ S T x₁ u v x₂

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 0-Prop instances -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- `↔_univ` is plain connection. -/
lemma connIn_univ_iff [Fintype V] (m : Current V) (a b : V) :
    ConnIn G (univ : Finset V) m a b ↔ CurrentConnected G m a b := by
  classical
  unfold ConnIn
  have : restrictCurrent (edgeInside (univ : Finset V)) m = m := by
    funext e
    unfold restrictCurrent
    rw [ite_eq_left]
    induction e using Sym2.ind with
    | h x y => simp [edgeInside]
  rw [this]

open Classical in
/-- **`ConnMono1` for re-rooted pairs (0 Props):**
`Z^{x₁u,∅}[u ↔ v] Z(ux₂) ≤ Z^{x₁u,ux₂}[u ↔ v] Z(∅)` (the cluster of `v` avoids every source on
`{u ↮ v}`; P35-C12c's `dce_firstMoment_conn_ge`). -/
theorem connMono1_reRooted {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u x₂ v : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) ∅ (fun m => CurrentConnected G m u v) *
        currentSum G β J (pairSrc u x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected G m u v) * currentSum G β J ∅ := by
  have h := dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ v
  have hc : doubleCurrentEventSum G β J (pairSrc x₁ u) ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J (pairSrc x₁ v) * currentSum G β J (pairSrc u v) := by
    rw [dce_conn_eq_ws, pairSrc_comm x₁ u, pairSrc_symmDiff_pairSrc]
  rw [hc, currentSum_pairSrc_eq_sm, currentSum_pairSrc_eq_sm, currentSum_pairSrc_eq_sm]
  have hZ := (currentSum_empty_pos G β J).le
  nlinarith [mul_le_mul_of_nonneg_right h hZ]

open Classical in
/-- **`ShellPairSourceMono` at `S = T = univ` (0 Props):** there the shell event is
`u ↔ v` (given `x₁ ↔ u`), and the claim is P35-C12c's sharp first-moment lower bound. -/
theorem shellPairSourceMono_univ {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u v x₂ : V) :
    twoPt G β J u x₂ * doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
        (fun m => ConnIn G univ m u v ∧ ConnIn G univ m v x₁) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G univ m u v ∧ ConnIn G univ m v x₁) := by
  -- both sides: the event is `u ↔ v` once `x₁ ↔ u`
  have key : ∀ B : Finset V, doubleCurrentEventSum G β J (pairSrc x₁ u) B
      (fun m => ConnIn G univ m u v ∧ ConnIn G univ m v x₁) =
      doubleCurrentEventSum G β J (pairSrc x₁ u) B (fun m => CurrentConnected G m u v) := by
    intro B
    rw [dce_add_sourceConn_ws G β J B x₁ u, dce_add_sourceConn_ws G β J B x₁ u
      (fun m => CurrentConnected G m u v)]
    refine dce_congr_ws G β J _ _ fun m => ?_
    simp only [connIn_univ_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, CurrentConnected.trans G
      (CurrentConnected.symm G h.1) (CurrentConnected.symm G h.2)⟩, h.2⟩⟩
  rw [key, key]
  have h := dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ v
  have hc : doubleCurrentEventSum G β J (pairSrc x₁ u) ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x₁ v * twoPt G β J u v) := by
    rw [dce_conn_eq_ws, pairSrc_comm x₁ u, pairSrc_symmDiff_pairSrc, currentSum_pairSrc_eq_sm,
      currentSum_pairSrc_eq_sm]
    ring
  rw [hc]
  calc _ = currentSum G β J ∅ ^ 2 * (twoPt G β J x₁ v * twoPt G β J u v *
        twoPt G β J u x₂) := by ring
    _ ≤ _ := h

/-! ### Core 2 -/

open Classical in
/-- **Diagonal `v = u` of Core 2 with `C₃ = 1` (0 Props, #149).** -/
theorem dce_k3_le_perm6_left_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u u ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u u w :=
  mp_k3_le_perm6_of_clusterSlack G hβ hJ x y u u w (k3ClusterSlack_left_self G hβ hJ x y u w)

open Classical in
/-- **Diagonal `w = u` of Core 2 with `C₃ = 1` (0 Props, #149).** -/
theorem dce_k3_le_perm6_right_self {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u u) ≤
      currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v u :=
  mp_k3_le_perm6_of_clusterSlack G hβ hJ x y u v u (k3ClusterSlack_right_self G hβ hJ x y u v)

lemma mpPerm6_nonneg_core {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) : 0 ≤ mpPerm6 G β J x y u v w := by
  have t := twoPt_nonneg_fm G hβ hJ
  unfold mpPerm6
  have := t x u; have := t u v; have := t v w; have := t w y; have := t u w; have := t w v
  have := t v y; have := t x v; have := t v u; have := t u y; have := t x w; have := t w u
  positivity

end FiniteGraph

open Classical in
/-- **Core 2 with `C₃ = 1` from #149's `K3ClusterSlack` on every finite ferromagnetic graph.** -/
theorem k3Perm6Bound_one_of_clusterSlack
    (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
      ∀ x y u v w : W, K3ClusterSlack H β J x y u v w) :
    K3Perm6Bound 1 := by
  intro W _ _ H _ β J hβ hJ x y u v w
  rw [one_mul]
  exact mp_k3_le_perm6_of_clusterSlack H hβ hJ x y u v w (h W H β J hβ hJ x y u v w)

/-- **Core 2 is monotone in the constant.** -/
theorem K3Perm6Bound.mono {C C' : ℝ} (hC : C ≤ C') (h : K3Perm6Bound C) : K3Perm6Bound C' := by
  intro W _ _ H _ β J hβ hJ x y u v w
  have hP := mul_nonneg (sq_nonneg (currentSum H β J ∅)) (mpPerm6_nonneg_core H hβ hJ x y u v w)
  exact (h W H β J hβ hJ x y u v w).trans (mul_le_mul_of_nonneg_right hC hP)

end Triviality
end Ising
end StatMech
