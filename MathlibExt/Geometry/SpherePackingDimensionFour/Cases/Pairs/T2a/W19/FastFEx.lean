/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastHom

/-!
# Structured fast Kronecker evaluator (`FEx` / `bindFEx`)

Evaluates polynomial expressions built from constants, variables, sums, products, univariate
polynomials (`poly`), and three-point `G3` kernel sums (`g3`: `∑_k bil(M_k, x, y) * H_k(x, y, z)`)
directly without a De Bruijn register environment:
- `Y^0, …, Y^d` and `H_0, …, H_{nr-1}` (in closed-form Legendre representation with pure power-of-2
  denominators) are computed once per `g3` node with strict CPS forcing (`bindHV`).
- Each matrix row `∑_{t2} M_k[t1][t2] * Y^{t2}` lifts `Y^0, …, Y^{L2-1}` once per `k` to a common
  `(ks, d0, d1, d2)` and then executes a pure integer dot product (`dotInt`) with zero per-entry
  lifts or `HV` allocations.
- `bindFEx_eq` proves `bindFEx c P e ks F kp x = bindH c P e.toEx ks F kp x`, reusing
  `PackedBernstein.Hom.sound_pieces` with zero duplicated soundness proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.W19.FastFEx

open PackedBernstein PackedBernstein.Hom D4Packing.CasePairs.T2a.FastHom

/-! ## Strict list/shape combinators and pure integer dot product -/

/-- Force a `List ℤ` elementwise to kernel literals before passing it to `k`. -/
def bindListInt {α : Type*} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | a :: l, k => bindInt a fun a' => bindListInt l fun l' => k (a' :: l')

theorem bindListInt_eq {α : Type*} : ∀ (l : List ℤ) (k : List ℤ → α), bindListInt l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [bindListInt, bindInt_eq, bindListInt_eq]

/-- Force a `List HV` elementwise to kernel literals before passing it to `k`. -/
def bindListHV {α : Type*} : List HV → (List HV → α) → α
  | [], k => k []
  | a :: l, k => bindHV a fun a' => bindListHV l fun l' => k (a' :: l')

theorem bindListHV_eq {α : Type*} : ∀ (l : List HV) (k : List HV → α), bindListHV l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [bindListHV, bindHV_eq, bindListHV_eq]

/-- Force all four components of a shape tuple before passing them to `k`. -/
def bindShape {α : Type*} (s : List ℕ × ℕ × ℕ × ℕ) (k : List ℕ → ℕ → ℕ → ℕ → α) : α :=
  match s with
  | (ks, d0, d1, d2) =>
    bindListNat ks fun ks' =>
    bindNat d0 fun d0' =>
    bindNat d1 fun d1' =>
    bindNat d2 fun d2' =>
      k ks' d0' d1' d2'

theorem bindShape_eq {α : Type*} (s : List ℕ × ℕ × ℕ × ℕ) (k : List ℕ → ℕ → ℕ → ℕ → α) :
    bindShape s k = k s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  rcases s with ⟨ks, d0, d1, d2⟩
  simp only [bindShape, bindListNat_eq, bindNat_eq]

/-- Pure integer dot product `∑ c_i * v_i` with linear accumulation. -/
def dotIntAcc : ℤ → List ℤ → List ℤ → ℤ
  | acc, [], _ => acc
  | acc, _, [] => acc
  | acc, c :: cs, v :: vs =>
    if c == 0 then dotIntAcc acc cs vs
    else dotIntAcc (acc + c * v) cs vs

/-- Pure integer dot product `∑ c_i * v_i`. -/
def dotInt (cs vs : List ℤ) : ℤ := dotIntAcc 0 cs vs

/-- Exact non-strict reference dot product for proofs. -/
def dotIntRef : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c * v + dotIntRef cs vs

theorem dotIntAcc_eq : ∀ (acc : ℤ) (cs vs : List ℤ),
    dotIntAcc acc cs vs = acc + dotIntRef cs vs
  | acc, [], _ => by simp [dotIntAcc, dotIntRef]
  | acc, _ :: _, [] => by simp [dotIntAcc, dotIntRef]
  | acc, c :: cs, v :: vs => by
    unfold dotIntAcc dotIntRef
    split_ifs with h
    · rw [beq_iff_eq] at h; subst h; simp [dotIntAcc_eq]
    · rw [dotIntAcc_eq]; ring

theorem dotInt_eq (cs vs : List ℤ) : dotInt cs vs = dotIntRef cs vs := by
  rw [dotInt, dotIntAcc_eq, zero_add]

/-- Combine `(ks, d0, d1, d2)` shapes over a list of `HV`s. -/
def maxShape : List HV → List ℕ × ℕ × ℕ × ℕ
  | [] => ([], 0, 0, 0)
  | [x] => (x.ks, x.d0, x.d1, x.d2)
  | x :: rest =>
    bindShape (maxShape rest) fun ks d0 d1 d2 =>
      (zmax x.ks ks, max x.d0 d0, max x.d1 d1, max x.d2 d2)

/-- Strict `maxShape` forcing all components. -/
def maxShapeS (xs : List HV) : List ℕ × ℕ × ℕ × ℕ := maxShape xs

/-- Lift every `HV` in a list to a common `(ks, d0, d1, d2)` at `(2^s0, 2^s1, 2^s2)`,
returning just the lifted integer values strictly forced. -/
def liftValsS (P : List ℕ) (s0 s1 s2 : ℕ) (ks : List ℕ) (d0 d1 d2 : ℕ) : List HV → List ℤ
  | [] => []
  | x :: xs =>
    bindInt (liftS P s0 s1 s2 x ks d0 d1 d2) fun v =>
      v :: liftValsS P s0 s1 s2 ks d0 d1 d2 xs

/-- Lift every `HV` in a list to a common `(ks, d0, d1, d2)` at `(1, 1, 1)`. -/
def liftVals1 (P : List ℕ) (ks : List ℕ) (d0 d1 d2 : ℕ) : List HV → List ℤ
  | [] => []
  | x :: xs =>
    bindInt (lift1 P x ks d0 d1 d2) fun v =>
      v :: liftVals1 P ks d0 d1 d2 xs

/-! ## Reference `Ex` linear combination matching lifted dot products -/

/-- Zero-scaled `Ex` carrying exact `(ks, d0, d1, d2)` so `hv` lifts sums to that shape. -/
def padEx (ks : List ℕ) (d0 d1 d2 : ℕ) : Ex :=
  let rec powV (i : ℕ) : ℕ → Ex
    | 0 => .c 1 []
    | n + 1 => .mul (.v i) (powV i n)
  .mul (.c 0 ks) (.mul (powV 0 d0) (.mul (powV 1 d1) (powV 2 d2)))

private theorem hv_powV (P : List ℕ) (b0 b1 b2 : ℤ) (i : ℕ) : ∀ n,
    (hv P b0 b1 b2 (padEx.powV i n)).ks = [] ∧
    (hv P b0 b1 b2 (padEx.powV i n)).d0 = (if i = 0 then n else 0) ∧
    (hv P b0 b1 b2 (padEx.powV i n)).d1 = (if i = 1 then n else 0) ∧
    (hv P b0 b1 b2 (padEx.powV i n)).d2 = (if i ≥ 2 then n else 0)
  | 0 => by simp [padEx.powV, hv]
  | n + 1 => by
    obtain ⟨hks, h0, h1, h2⟩ := hv_powV P b0 b1 b2 i n
    rcases i with _ | _ | i <;> simp [padEx.powV, hv, zadd, hks, h0, h1, h2] <;> omega

private theorem hv_padEx (P : List ℕ) (b0 b1 b2 : ℤ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    hv P b0 b1 b2 (padEx ks d0 d1 d2) = ⟨0, ks, d0, d1, d2⟩ := by
  have p0 := hv_powV P b0 b1 b2 0 d0
  have p1 := hv_powV P b0 b1 b2 1 d1
  have p2 := hv_powV P b0 b1 b2 2 d2
  simp only [padEx, hv, zero_mul, p0.1, p1.1, p2.1, p0.2.1, p0.2.2.1, p0.2.2.2,
    p1.2.1, p1.2.2.1, p1.2.2.2, p2.2.1, p2.2.2.1, p2.2.2.2]
  have hz : zadd ks (zadd [] (zadd [] [])) = ks := by cases ks <;> rfl
  simp [hz]

private theorem ev_padEx (P : List ℕ) (z : Fin 3 → ℝ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    (padEx ks d0 d1 d2).ev P z = 0 := by
  simp [padEx, Ex.ev]

private theorem padEx_abs (ks : List ℕ) (d0 d1 d2 : ℕ) :
    (padEx ks d0 d1 d2).abs = padEx ks d0 d1 d2 := by
  have hp : ∀ i n, (padEx.powV i n).abs = padEx.powV i n := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [padEx.powV, Ex.abs, ih]
  simp [padEx, Ex.abs, hp]

/-- Reference `Ex` for `∑ c_i * es_i` padded to a target shape `(ks, d0, d1, d2)`. -/
def dotExAux (cs : List ℤ) (es : List Ex) (pad : Ex) : Ex :=
  match cs, es with
  | [], _ => pad
  | _, [] => pad
  | c :: cs, e :: es => .add (.mul (.c c []) e) (dotExAux cs es pad)

/-- `zmax` with a dominating exponent list is the dominating list (elementwise). -/
private theorem zmax_eq_right_of_le : ∀ {a b : List ℕ},
    (∀ j, a.getD j 0 ≤ b.getD j 0) → a.length ≤ b.length → zmax a b = b
  | [], b, _, _ => by simp [zmax]
  | a :: l, [], _, hlen => by simp at hlen
  | a :: l, b :: l', hle, hlen => by
    simp only [zmax]
    have h0 : a ≤ b := hle 0
    have hrest := zmax_eq_right_of_le (a := l) (b := l')
      (fun j => hle (j + 1)) (by simp at hlen; omega)
    rw [Nat.max_eq_right h0, hrest]

private theorem pscale_self (P ks : List ℕ) : pscale P ks ks = 1 := by
  rw [pscale_eq]
  refine Finset.prod_eq_one fun j _ => ?_
  simp

private theorem lift_self (P : List ℕ) (b0 b1 b2 : ℤ) (v : ℤ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    lift P b0 b1 b2 ⟨v, ks, d0, d1, d2⟩ ks d0 d1 d2 = v := by
  simp [lift, pscale_self]

/-- Dominance of shape `s` over every `HV` in `xs`. -/
def ShapeDom (ks : List ℕ) (d0 d1 d2 : ℕ) (xs : List HV) : Prop :=
  ∀ x ∈ xs, (∀ j, x.ks.getD j 0 ≤ ks.getD j 0) ∧ x.ks.length ≤ ks.length ∧
    x.d0 ≤ d0 ∧ x.d1 ≤ d1 ∧ x.d2 ≤ d2

private theorem zmax_length (a b : List ℕ) : (zmax a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [zmax]
  | cons x a ih =>
    cases b with
    | nil => simp [zmax]
    | cons y b => simp [zmax, ih]

theorem maxShape_dom : ∀ xs : List HV,
    let s := maxShape xs
    ShapeDom s.1 s.2.1 s.2.2.1 s.2.2.2 xs
  | [] => fun _ h => by simp at h
  | [x] => fun y hy => by
    simp only [List.mem_singleton] at hy; subst hy
    exact ⟨fun _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | x :: y :: rest => by
    have ih := maxShape_dom (y :: rest)
    dsimp only at ih ⊢
    intro z hz
    simp only [maxShape, bindShape_eq]
    rcases List.mem_cons.mp hz with rfl | hz'
    · refine ⟨fun j => by rw [zmax_getD]; exact le_max_left _ _,
        by rw [zmax_length]; exact le_max_left _ _, le_max_left _ _, le_max_left _ _,
        le_max_left _ _⟩
    · obtain ⟨hks, hlen, h0, h1, h2⟩ := ih z hz'
      refine ⟨fun j => by rw [zmax_getD]; exact (hks j).trans (le_max_right _ _),
        by rw [zmax_length]; exact hlen.trans (le_max_right _ _),
        h0.trans (le_max_right _ _), h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩

private theorem hv_dotExAux (P : List ℕ) (b0 b1 b2 : ℤ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    ∀ (cs : List ℤ) (es : List Ex),
      ShapeDom ks d0 d1 d2 (es.map (hv P b0 b1 b2)) →
      hv P b0 b1 b2 (dotExAux cs es (padEx ks d0 d1 d2)) =
        ⟨dotIntRef cs (es.map fun e => lift P b0 b1 b2 (hv P b0 b1 b2 e) ks d0 d1 d2),
          ks, d0, d1, d2⟩
  | [], _, _ => by simp [dotExAux, dotIntRef, hv_padEx]
  | _ :: _, [], _ => by simp [dotExAux, dotIntRef, hv_padEx]
  | c :: cs, e :: es, hdom => by
    have hdom_tail : ShapeDom ks d0 d1 d2 (es.map (hv P b0 b1 b2)) :=
      fun x hx => hdom x (by simp [hx])
    have ih := hv_dotExAux P b0 b1 b2 ks d0 d1 d2 cs es hdom_tail
    obtain ⟨hks, hlen, h0, h1, h2⟩ := hdom (hv P b0 b1 b2 e) (by simp)
    have hz : zadd [] (hv P b0 b1 b2 e).ks = (hv P b0 b1 b2 e).ks := rfl
    simp only [dotExAux, hv, ih, hz, Nat.zero_add, zmax_eq_right_of_le hks hlen,
      Nat.max_eq_right h0, Nat.max_eq_right h1, Nat.max_eq_right h2, lift_self,
      List.map_cons, dotIntRef]
    congr 1
    simp only [lift]
    ring

private theorem liftValsS_eq (P : List ℕ) (s0 s1 s2 : ℕ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    ∀ xs : List HV, liftValsS P s0 s1 s2 ks d0 d1 d2 xs =
      xs.map fun x => lift P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ)
        x ks d0 d1 d2
  | [] => rfl
  | x :: xs => by
    simp only [liftValsS, bindInt_eq, liftS_eq, liftValsS_eq P s0 s1 s2 ks d0 d1 d2 xs,
      List.map_cons]

private theorem liftVals1_eq (P : List ℕ) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    ∀ xs : List HV, liftVals1 P ks d0 d1 d2 xs = xs.map fun x => lift P 1 1 1 x ks d0 d1 d2
  | [] => rfl
  | x :: xs => by
    simp only [liftVals1, bindInt_eq, lift1_eq, liftVals1_eq P ks d0 d1 d2 xs, List.map_cons]

/-! ## Strict powers, Legendre `H_k`, and bilinear forms -/

/-- Strictly compute `[1, x, x^2, …, x^n]` in `HV`. -/
def powsHV (x : HV) : ℕ → List HV
  | 0 => [⟨1, [], 0, 0, 0⟩]
  | n + 1 =>
    let rec go (cur : HV) : ℕ → List HV
      | 0 => []
      | k + 1 => bindHV (mulHV cur x) fun nxt => nxt :: go nxt k
    ⟨1, [], 0, 0, 0⟩ :: go ⟨1, [], 0, 0, 0⟩ (n + 1)

/-- Reference `[1, x, x^2, …, x^n]` as `Ex` list. -/
def powsEx (x : Ex) : ℕ → List Ex
  | 0 => [.c 1 []]
  | n + 1 =>
    let rec go (cur : Ex) : ℕ → List Ex
      | 0 => []
      | k + 1 => let nxt := .mul cur x; nxt :: go nxt k
    .c 1 [] :: go (.c 1 []) (n + 1)

private theorem powsHV_go_eq (P : List ℕ) (b0 b1 b2 : ℤ) (x : Ex) :
    ∀ (cur : Ex) (k : ℕ),
      powsHV.go (hv P b0 b1 b2 x) (hv P b0 b1 b2 cur) k =
        (powsEx.go x cur k).map (hv P b0 b1 b2)
  | _, 0 => rfl
  | cur, k + 1 => by
    simp only [powsHV.go, powsEx.go, bindHV_eq, List.map_cons]
    have hm : mulHV (hv P b0 b1 b2 cur) (hv P b0 b1 b2 x) = hv P b0 b1 b2 (.mul cur x) := rfl
    rw [hm, powsHV_go_eq P b0 b1 b2 x (.mul cur x) k]

theorem powsHV_eq (P : List ℕ) (b0 b1 b2 : ℤ) (x : Ex) (n : ℕ) :
    powsHV (hv P b0 b1 b2 x) n = (powsEx x n).map (hv P b0 b1 b2) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [powsHV, powsEx, List.map_cons]
    have h1 : (⟨1, [], 0, 0, 0⟩ : HV) = hv P b0 b1 b2 (.c 1 []) := rfl
    rw [h1, powsHV_go_eq]

private theorem powsEx_abs_go (x : Ex) : ∀ (cur : Ex) (k : ℕ),
    (powsEx.go x cur k).map Ex.abs = powsEx.go x.abs cur.abs k
  | _, 0 => rfl
  | cur, k + 1 => by simp [powsEx.go, Ex.abs, powsEx_abs_go]

theorem powsEx_abs (x : Ex) (n : ℕ) : (powsEx x n).map Ex.abs = powsEx x.abs n := by
  cases n with
  | zero => rfl
  | succ n => simp [powsEx, Ex.abs, powsEx_abs_go]

/-- Closed-form Legendre polynomial data `(p2_exp, integer_coeffs)` for `k = 0..18` (the 19-form copy, `T2a/W19`):
`2 ^ p2_exp * H_k(a, b) = a^(k % 2) * ∑_{j=0}^{k/2} c_j * (a^2)^(k/2 - j) * b^j`. -/
def legData : ℕ → ℕ × List ℤ
  | 0 => (0, [1])
  | 1 => (0, [1])
  | 2 => (1, [3, -1])
  | 3 => (1, [5, -3])
  | 4 => (3, [35, -30, 3])
  | 5 => (3, [63, -70, 15])
  | 6 => (4, [231, -315, 105, -5])
  | 7 => (4, [429, -693, 315, -35])
  | 8 => (7, [6435, -12012, 6930, -1260, 35])
  | 9 => (7, [12155, -25740, 18018, -4620, 315])
  | 10 => (8, [46189, -109395, 90090, -30030, 3465, -63])
  | 11 => (8, [88179, -230945, 218790, -90090, 15015, -693])
  | 12 => (10, [676039, -1939938, 2078505, -1021020, 225225, -18018, 231])
  | 13 => (10, [1300075, -4056234, 4849845, -2771340, 765765, -90090, 3003])
  | 14 => (11, [5014575, -16900975, 22309287, -14549535, 4849845, -765765, 45045, -429])
  | 15 => (11, [9694845, -35102025, 50702925, -37182145, 14549535, -2909907, 255255, -6435])
  | 16 => (15, [300540195, -1163381400, 1825305300, -1487285800, 669278610, -162954792, 19399380, -875160, 6435])
  | 17 => (15, [583401555, -2404321560, 4071834900, -3650610600, 1859107250, -535422888, 81477396, -5542680, 109395])
  | 18 => (16, [2268783825, -9917826435, 18032411700, -17644617900, 10039179150, -3346393050, 624660036, -58198140, 2078505, -12155])
  | _ => (0, [])

/-- Exponent list for `2 ^ d` along `P` (index `i2` of prime `2` in `P`). -/
def pow2Ks (i2 d : ℕ) : List ℕ :=
  if d = 0 then [] else List.replicate i2 0 ++ [d]

/-- Build `[a2^m, a2^(m-1)*b, …, b^m]` from precomputed `pa = [1, a2, …, a2^m]` and
`pb = [1, b, …, b^m]` in `HV`. -/
def homMonsHV (pa pb : List HV) (m : ℕ) : List HV :=
  (List.range (m + 1)).map fun j => mulHV (pa.getD (m - j) hvZero) (pb.getD j hvZero)

/-- Reference `Ex` list for `homMonsHV`. -/
def homMonsEx (pa pb : List Ex) (m : ℕ) : List Ex :=
  (List.range (m + 1)).map fun j => .mul (pa.getD (m - j) exZero) (pb.getD j exZero)

/-- Strict `H_k` list for `k = 0..nr-1` at `(2^s0, 2^s1, 2^s2)`, given forced `x, y, z : HV`. -/
def legListHVS (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr : ℕ) : List HV :=
  if nr ≤ 1 then
    if nr = 0 then [] else [⟨1, [], 0, 0, 0⟩]
  else
    bindHV (smulHV (-1) (mulHV x y)) fun nxy =>
    bindHV (addHVS P s0 s1 s2 z nxy) fun a =>
    bindHV (mulHV a a) fun a2 =>
    bindHV (smulHV (-1) (mulHV x x)) fun nxx =>
    bindHV (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩ nxx) fun ox =>
    bindHV (smulHV (-1) (mulHV y y)) fun nyy =>
    bindHV (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩ nyy) fun oy =>
    bindHV (mulHV ox oy) fun b =>
    bindNat ((nr - 1) / 2) fun maxM =>
    bindListHV (powsHV a2 maxM) fun pa =>
    bindListHV (powsHV b maxM) fun pb =>
      (List.range nr).map fun k =>
        if k = 0 then ⟨1, [], 0, 0, 0⟩
        else if k = 1 then a
        else
          let (d2p, cs) := legData k
          bindListHV (homMonsHV pa pb (k / 2)) fun mons =>
          bindShape (maxShape mons) fun ks d0 d1 d2 =>
          bindListInt (liftValsS P s0 s1 s2 ks d0 d1 d2 mons) fun vals =>
          bindHV ⟨dotInt cs vals, ks, d0, d1, d2⟩ fun h0 =>
          bindHV (if k % 2 = 1 then mulHV a h0 else h0) fun h1 =>
            if d2p = 0 then h1 else mulHV ⟨1, pow2Ks i2 d2p, 0, 0, 0⟩ h1

/-- Strict `H_k` list for `e.abs` at `(1, 1, 1)`. -/
def legListAbs1 (P : List ℕ) (i2 : ℕ) (x y z : HV) (nr : ℕ) : List HV :=
  if nr ≤ 1 then
    if nr = 0 then [] else [⟨1, [], 0, 0, 0⟩]
  else
    bindHV (smulHV 1 (mulHV x y)) fun nxy =>
    bindHV (addHV1 P z nxy) fun a =>
    bindHV (mulHV a a) fun a2 =>
    bindHV (smulHV 1 (mulHV x x)) fun nxx =>
    bindHV (addHV1 P ⟨1, [], 0, 0, 0⟩ nxx) fun ox =>
    bindHV (smulHV 1 (mulHV y y)) fun nyy =>
    bindHV (addHV1 P ⟨1, [], 0, 0, 0⟩ nyy) fun oy =>
    bindHV (mulHV ox oy) fun b =>
    bindNat ((nr - 1) / 2) fun maxM =>
    bindListHV (powsHV a2 maxM) fun pa =>
    bindListHV (powsHV b maxM) fun pb =>
      (List.range nr).map fun k =>
        if k = 0 then ⟨1, [], 0, 0, 0⟩
        else if k = 1 then a
        else
          let (d2p, cs) := legData k
          bindListHV (homMonsHV pa pb (k / 2)) fun mons =>
          bindShape (maxShape mons) fun ks d0 d1 d2 =>
          bindListInt (liftVals1 P ks d0 d1 d2 mons) fun vals =>
          bindHV ⟨dotInt (cs.map fun c => (c.natAbs : ℤ)) vals, ks, d0, d1, d2⟩ fun h0 =>
          bindHV (if k % 2 = 1 then mulHV a h0 else h0) fun h1 =>
            if d2p = 0 then h1 else mulHV ⟨1, pow2Ks i2 d2p, 0, 0, 0⟩ h1

/-- Reference `Ex` list matching `legListHVS` and `legListAbs1`. -/
def legListEx (P : List ℕ) (i2 : ℕ) (x y z : Ex) (nr : ℕ) : List Ex :=
  if nr ≤ 1 then
    if nr = 0 then [] else [.c 1 []]
  else
    let a := .add z (.mul (.c (-1) []) (.mul x y))
    let a2 := .mul a a
    let b := .mul (.add (.c 1 []) (.mul (.c (-1) []) (.mul x x)))
      (.add (.c 1 []) (.mul (.c (-1) []) (.mul y y)))
    let maxM := (nr - 1) / 2
    let pa := powsEx a2 maxM
    let pb := powsEx b maxM
    (List.range nr).map fun k =>
      if k = 0 then .c 1 []
      else if k = 1 then a
      else
        let (d2p, cs) := legData k
        let mons := homMonsEx pa pb (k / 2)
        let sh := maxShape (mons.map (hv P 1 1 1))
        let h0 := dotExAux cs mons (padEx sh.1 sh.2.1 sh.2.2.1 sh.2.2.2)
        let h1 := if k % 2 = 1 then .mul a h0 else h0
        if d2p = 0 then h1 else .mul (.c 1 (pow2Ks i2 d2p)) h1

/-! ### Shape invariance of `hv` across evaluation points -/

private theorem hv_shape_eq (P : List ℕ) (b0 b1 b2 c0 c1 c2 : ℤ) : ∀ e : Ex,
    (hv P b0 b1 b2 e).ks = (hv P c0 c1 c2 e).ks ∧
    (hv P b0 b1 b2 e).d0 = (hv P c0 c1 c2 e).d0 ∧
    (hv P b0 b1 b2 e).d1 = (hv P c0 c1 c2 e).d1 ∧
    (hv P b0 b1 b2 e).d2 = (hv P c0 c1 c2 e).d2
  | .c _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | .v 0 => ⟨rfl, rfl, rfl, rfl⟩
  | .v 1 => ⟨rfl, rfl, rfl, rfl⟩
  | .v (_ + 2) => ⟨rfl, rfl, rfl, rfl⟩
  | .add a b => by
    obtain ⟨a1, a2, a3, a4⟩ := hv_shape_eq P b0 b1 b2 c0 c1 c2 a
    obtain ⟨b1', b2', b3, b4⟩ := hv_shape_eq P b0 b1 b2 c0 c1 c2 b
    simp [hv, a1, a2, a3, a4, b1', b2', b3, b4]
  | .mul a b => by
    obtain ⟨a1, a2, a3, a4⟩ := hv_shape_eq P b0 b1 b2 c0 c1 c2 a
    obtain ⟨b1', b2', b3, b4⟩ := hv_shape_eq P b0 b1 b2 c0 c1 c2 b
    simp [hv, a1, a2, a3, a4, b1', b2', b3, b4]

private theorem map_getD {α β : Type} (f : α → β) (a : α) (l : List α) (i : ℕ) :
    (l.map f).getD i (f a) = f (l.getD i a) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => cases i <;> [rfl; exact ih _]

private theorem maxShape_congr : ∀ {l1 l2 : List HV},
    l1.length = l2.length →
    (∀ i, (l1.getD i hvZero).ks = (l2.getD i hvZero).ks ∧
          (l1.getD i hvZero).d0 = (l2.getD i hvZero).d0 ∧
          (l1.getD i hvZero).d1 = (l2.getD i hvZero).d1 ∧
          (l1.getD i hvZero).d2 = (l2.getD i hvZero).d2) →
    maxShape l1 = maxShape l2
  | [], [], _, _ => rfl
  | [x], [y], _, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h 0
    simp only [List.getD_cons_zero] at h1 h2 h3 h4
    simp [maxShape, h1, h2, h3, h4]
  | x :: a :: l1, y :: b :: l2, hlen, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h 0
    simp only [List.getD_cons_zero] at h1 h2 h3 h4
    have ih := maxShape_congr (l1 := a :: l1) (l2 := b :: l2) (by simpa using hlen)
      (fun i => by simpa using h (i + 1))
    simp [maxShape, bindShape_eq, h1, h2, h3, h4, ih]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen

private theorem maxShape_hv_eq (P : List ℕ) (b0 b1 b2 c0 c1 c2 : ℤ) (es : List Ex) :
    maxShape (es.map (hv P b0 b1 b2)) = maxShape (es.map (hv P c0 c1 c2)) := by
  refine maxShape_congr (by simp) fun i => ?_
  have g1 : (es.map (hv P b0 b1 b2)).getD i hvZero = hv P b0 b1 b2 (es.getD i exZero) :=
    map_getD (hv P b0 b1 b2) exZero es i
  have g2 : (es.map (hv P c0 c1 c2)).getD i hvZero = hv P c0 c1 c2 (es.getD i exZero) :=
    map_getD (hv P c0 c1 c2) exZero es i
  rw [g1, g2]
  exact hv_shape_eq P b0 b1 b2 c0 c1 c2 _

private theorem maxShape_hv_abs (P : List ℕ) (es : List Ex) :
    maxShape ((es.map Ex.abs).map (hv P 1 1 1)) = maxShape (es.map (hv P 1 1 1)) := by
  refine maxShape_congr (by simp) fun i => ?_
  have g1 : ((es.map Ex.abs).map (hv P 1 1 1)).getD i hvZero =
      hv P 1 1 1 (es.getD i exZero).abs :=
    (map_getD (hv P 1 1 1) exZero (es.map Ex.abs) i).trans
      (congrArg (hv P 1 1 1) (map_getD Ex.abs exZero es i))
  have g2 : (es.map (hv P 1 1 1)).getD i hvZero = hv P 1 1 1 (es.getD i exZero) :=
    map_getD (hv P 1 1 1) exZero es i
  rw [g1, g2, hv_hp, hv_hp]
  exact hp_abs_shape P _

private theorem homMonsHV_eq (P : List ℕ) (b0 b1 b2 : ℤ) (pa pb : List Ex) (m : ℕ) :
    homMonsHV (pa.map (hv P b0 b1 b2)) (pb.map (hv P b0 b1 b2)) m =
      (homMonsEx pa pb m).map (hv P b0 b1 b2) := by
  simp only [homMonsHV, homMonsEx, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have g1 : (pa.map (hv P b0 b1 b2)).getD (m - j) hvZero =
      hv P b0 b1 b2 (pa.getD (m - j) exZero) :=
    map_getD (hv P b0 b1 b2) exZero pa (m - j)
  have g2 : (pb.map (hv P b0 b1 b2)).getD j hvZero = hv P b0 b1 b2 (pb.getD j exZero) :=
    map_getD (hv P b0 b1 b2) exZero pb j
  simp only [Function.comp_apply, g1, g2]
  rfl

private theorem homMonsEx_abs (pa pb : List Ex) (m : ℕ) :
    (homMonsEx pa pb m).map Ex.abs = homMonsEx (pa.map Ex.abs) (pb.map Ex.abs) m := by
  simp only [homMonsEx, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have g1 : (pa.map Ex.abs).getD (m - j) exZero = (pa.getD (m - j) exZero).abs :=
    map_getD Ex.abs exZero pa (m - j)
  have g2 : (pb.map Ex.abs).getD j exZero = (pb.getD j exZero).abs :=
    map_getD Ex.abs exZero pb j
  simp only [Function.comp_apply, Ex.abs, g1, g2]

private theorem dotExAux_abs (cs : List ℤ) (es : List Ex) (ks : List ℕ) (d0 d1 d2 : ℕ) :
    (dotExAux cs es (padEx ks d0 d1 d2)).abs =
      dotExAux (cs.map fun c => (c.natAbs : ℤ)) (es.map Ex.abs) (padEx ks d0 d1 d2) := by
  induction cs generalizing es with
  | nil => simp [dotExAux, padEx_abs]
  | cons c cs ih =>
    cases es with
    | nil => simp [dotExAux, padEx_abs]
    | cons e es => simp [dotExAux, Ex.abs, ih]

theorem legListHVS_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : Ex) (nr : ℕ) :
    let b0 : ℤ := ((2 ^ s0 : ℕ) : ℤ)
    let b1 : ℤ := ((2 ^ s1 : ℕ) : ℤ)
    let b2 : ℤ := ((2 ^ s2 : ℕ) : ℤ)
    legListHVS P i2 s0 s1 s2 (hv P b0 b1 b2 x) (hv P b0 b1 b2 y) (hv P b0 b1 b2 z) nr =
      (legListEx P i2 x y z nr).map (hv P b0 b1 b2) := by
  intro b0 b1 b2
  unfold legListHVS legListEx
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [bindHV_eq, bindNat_eq, bindListHV_eq, bindShape_eq, bindListInt_eq, List.map_map]
    set aEx : Ex := .add z (.mul (.c (-1) []) (.mul x y))
    set a2Ex : Ex := .mul aEx aEx
    set bEx : Ex := .mul (.add (.c 1 []) (.mul (.c (-1) []) (.mul x x)))
      (.add (.c 1 []) (.mul (.c (-1) []) (.mul y y)))
    have ha : addHVS P s0 s1 s2 (hv P b0 b1 b2 z)
        (smulHV (-1) (mulHV (hv P b0 b1 b2 x) (hv P b0 b1 b2 y))) = hv P b0 b1 b2 aEx := by
      simp [aEx, addHVS, smulHV, mulHV, hv, bindListNat_eq, bindNat_eq, liftS_eq, b0, b1, b2,
        zadd]
    have ha2 : mulHV (hv P b0 b1 b2 aEx) (hv P b0 b1 b2 aEx) = hv P b0 b1 b2 a2Ex := rfl
    have hb : mulHV (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩
          (smulHV (-1) (mulHV (hv P b0 b1 b2 x) (hv P b0 b1 b2 x))))
        (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩
          (smulHV (-1) (mulHV (hv P b0 b1 b2 y) (hv P b0 b1 b2 y)))) = hv P b0 b1 b2 bEx := by
      simp [bEx, addHVS, smulHV, mulHV, hv, bindListNat_eq, bindNat_eq, liftS_eq, b0, b1, b2,
        zadd]
    rw [ha, ha2, hb, powsHV_eq, powsHV_eq]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    by_cases hk0 : k = 0
    · simp [hk0, hv]
    · by_cases hk1 : k = 1
      · simp [hk1]
      · simp only [hk0, hk1, ↓reduceIte]
        rw [homMonsHV_eq]
        set mons := homMonsEx (powsEx a2Ex ((nr - 1) / 2)) (powsEx bEx ((nr - 1) / 2)) (k / 2)
        have hsh : maxShape (mons.map (hv P b0 b1 b2)) = maxShape (mons.map (hv P 1 1 1)) :=
          maxShape_hv_eq P b0 b1 b2 1 1 1 mons
        rw [hsh]
        set sh := maxShape (mons.map (hv P 1 1 1))
        have hdom : ShapeDom sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 (mons.map (hv P b0 b1 b2)) := by
          rw [← hsh]; exact maxShape_dom _
        have hdot : (⟨dotInt (legData k).2 (liftValsS P s0 s1 s2 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
            (mons.map (hv P b0 b1 b2))), sh.1, sh.2.1, sh.2.2.1, sh.2.2.2⟩ : HV) =
            hv P b0 b1 b2 (dotExAux (legData k).2 mons (padEx sh.1 sh.2.1 sh.2.2.1 sh.2.2.2)) := by
          rw [liftValsS_eq, List.map_map, dotInt_eq]
          exact (hv_dotExAux P b0 b1 b2 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 (legData k).2 mons hdom).symm
        rw [hdot]
        split_ifs <;> rfl

theorem legListAbs1_eq (P : List ℕ) (i2 : ℕ) (x y z : Ex) (nr : ℕ) :
    legListAbs1 P i2 (hv P 1 1 1 x.abs) (hv P 1 1 1 y.abs) (hv P 1 1 1 z.abs) nr =
      (legListEx P i2 x y z nr).map fun e => hv P 1 1 1 e.abs := by
  unfold legListAbs1 legListEx
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [bindHV_eq, bindNat_eq, bindListHV_eq, bindShape_eq, bindListInt_eq, List.map_map]
    set aEx : Ex := .add z (.mul (.c (-1) []) (.mul x y))
    set a2Ex : Ex := .mul aEx aEx
    set bEx : Ex := .mul (.add (.c 1 []) (.mul (.c (-1) []) (.mul x x)))
      (.add (.c 1 []) (.mul (.c (-1) []) (.mul y y)))
    have ha : addHV1 P (hv P 1 1 1 z.abs)
        (smulHV 1 (mulHV (hv P 1 1 1 x.abs) (hv P 1 1 1 y.abs))) = hv P 1 1 1 aEx.abs := by
      simp [aEx, Ex.abs, addHV1, smulHV, mulHV, hv, bindListNat_eq, bindNat_eq, lift1_eq, zadd]
    have ha2 : mulHV (hv P 1 1 1 aEx.abs) (hv P 1 1 1 aEx.abs) = hv P 1 1 1 a2Ex.abs := rfl
    have hb : mulHV (addHV1 P ⟨1, [], 0, 0, 0⟩
          (smulHV 1 (mulHV (hv P 1 1 1 x.abs) (hv P 1 1 1 x.abs))))
        (addHV1 P ⟨1, [], 0, 0, 0⟩
          (smulHV 1 (mulHV (hv P 1 1 1 y.abs) (hv P 1 1 1 y.abs)))) = hv P 1 1 1 bEx.abs := by
      simp [bEx, Ex.abs, addHV1, smulHV, mulHV, hv, bindListNat_eq, bindNat_eq, lift1_eq, zadd]
    rw [ha, ha2, hb, powsHV_eq, powsHV_eq, ← powsEx_abs, ← powsEx_abs]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    by_cases hk0 : k = 0
    · simp [hk0, Ex.abs, hv]
    · by_cases hk1 : k = 1
      · simp [hk1]
      · simp only [hk0, hk1, ↓reduceIte]
        rw [homMonsHV_eq]
        set mons := homMonsEx (powsEx a2Ex ((nr - 1) / 2)) (powsEx bEx ((nr - 1) / 2)) (k / 2)
        have hmabs : homMonsEx ((powsEx a2Ex ((nr - 1) / 2)).map Ex.abs)
            ((powsEx bEx ((nr - 1) / 2)).map Ex.abs) (k / 2) = mons.map Ex.abs :=
          (homMonsEx_abs _ _ _).symm
        rw [hmabs]
        have hsh : maxShape ((mons.map Ex.abs).map (hv P 1 1 1)) =
            maxShape (mons.map (hv P 1 1 1)) := maxShape_hv_abs P mons
        rw [hsh]
        set sh := maxShape (mons.map (hv P 1 1 1))
        have hdom : ShapeDom sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
            ((mons.map Ex.abs).map (hv P 1 1 1)) := by
          rw [← hsh]; exact maxShape_dom _
        have hdot : (⟨dotInt ((legData k).2.map fun c => (c.natAbs : ℤ))
            (liftVals1 P sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 ((mons.map Ex.abs).map (hv P 1 1 1))),
            sh.1, sh.2.1, sh.2.2.1, sh.2.2.2⟩ : HV) =
            hv P 1 1 1 (dotExAux (legData k).2 mons (padEx sh.1 sh.2.1 sh.2.2.1 sh.2.2.2)).abs := by
          rw [liftVals1_eq, List.map_map, dotInt_eq, dotExAux_abs]
          exact (hv_dotExAux P 1 1 1 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
            ((legData k).2.map fun c => (c.natAbs : ℤ)) (mons.map Ex.abs) hdom).symm
        rw [hdot]
        split_ifs <;> rfl

/-! ## Strict double-dot bilinear and `G3` evaluators -/

private theorem zadd_getD : ∀ (a b : List ℕ) (j : ℕ),
    (zadd a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], b, j => by simp [zadd]
  | a :: l, [], j => by simp [zadd]
  | a :: l, b :: l', 0 => by simp [zadd]
  | a :: l, b :: l', j + 1 => by
    simp only [zadd, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    exact zadd_getD l l' j

private theorem zadd_length : ∀ (a b : List ℕ), (zadd a b).length = max a.length b.length
  | [], b => by simp [zadd]
  | a :: l, [] => by simp [zadd]
  | a :: l, b :: l' => by simp [zadd, zadd_length l l']

private theorem pscale_zadd (P ksY a b : List ℕ) :
    pscale P (zadd ksY a) (zadd ksY b) = pscale P a b := by
  rw [pscale_eq, pscale_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zadd_getD, zadd_getD, Nat.add_sub_add_left]

/-- Reference `Ex` for bilinear form `∑_{t1,t2} M[t1][t2] * ys[t2] * xs[t1]` padded to
`(padY * padX)`. -/
def dotExBil (M : List (List ℤ)) (xs ys : List Ex) (padX padY : Ex) : Ex :=
  match M, xs with
  | [], _ => .mul padY padX
  | _, [] => .mul padY padX
  | row :: rows, x :: xs' =>
    .add (.mul (dotExAux row ys padY) x) (dotExBil rows xs' ys padX padY)

private theorem dotExBil_abs (M : List (List ℤ)) (xs ys : List Ex)
    (ksX : List ℕ) (dX0 dX1 dX2 : ℕ) (ksY : List ℕ) (dY0 dY1 dY2 : ℕ) :
    (dotExBil M xs ys (padEx ksX dX0 dX1 dX2) (padEx ksY dY0 dY1 dY2)).abs =
      dotExBil (M.map fun row => row.map fun c => (c.natAbs : ℤ))
        (xs.map Ex.abs) (ys.map Ex.abs)
        (padEx ksX dX0 dX1 dX2) (padEx ksY dY0 dY1 dY2) := by
  induction M generalizing xs with
  | nil => simp [dotExBil, Ex.abs, padEx_abs]
  | cons row rows ih =>
    cases xs with
    | nil => simp [dotExBil, Ex.abs, padEx_abs]
    | cons x xs' => simp [dotExBil, Ex.abs, dotExAux_abs, ih]

private theorem hv_dotExBil (P : List ℕ) (b0 b1 b2 : ℤ)
    (ksX : List ℕ) (dX0 dX1 dX2 : ℕ) (ksY : List ℕ) (dY0 dY1 dY2 : ℕ)
    (ys : List Ex) (hdomY : ShapeDom ksY dY0 dY1 dY2 (ys.map (hv P b0 b1 b2))) :
    ∀ (M : List (List ℤ)) (xs : List Ex),
      ShapeDom ksX dX0 dX1 dX2 (xs.map (hv P b0 b1 b2)) →
      hv P b0 b1 b2 (dotExBil M xs ys (padEx ksX dX0 dX1 dX2) (padEx ksY dY0 dY1 dY2)) =
        ⟨dotIntRef
            (M.map fun row =>
              dotIntRef row (ys.map fun e => lift P b0 b1 b2 (hv P b0 b1 b2 e) ksY dY0 dY1 dY2))
            (xs.map fun e => lift P b0 b1 b2 (hv P b0 b1 b2 e) ksX dX0 dX1 dX2),
          zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩
  | [], _, _ => by simp [dotExBil, dotIntRef, hv, hv_padEx]
  | _ :: _, [], _ => by simp [dotExBil, dotIntRef, hv, hv_padEx]
  | row :: rows, x :: xs', hdomX => by
    have hdomX_tail : ShapeDom ksX dX0 dX1 dX2 (xs'.map (hv P b0 b1 b2)) :=
      fun e he => hdomX e (by simp [he])
    have ih := hv_dotExBil P b0 b1 b2 ksX dX0 dX1 dX2 ksY dY0 dY1 dY2 ys hdomY rows xs' hdomX_tail
    have hrow := hv_dotExAux P b0 b1 b2 ksY dY0 dY1 dY2 row ys hdomY
    obtain ⟨hks, hlen, h0, h1, h2⟩ := hdomX (hv P b0 b1 b2 x) (by simp)
    have hksZ : ∀ j, (zadd ksY (hv P b0 b1 b2 x).ks).getD j 0 ≤ (zadd ksY ksX).getD j 0 :=
      fun j => by rw [zadd_getD, zadd_getD]; exact Nat.add_le_add_left (hks j) _
    have hlenZ : (zadd ksY (hv P b0 b1 b2 x).ks).length ≤ (zadd ksY ksX).length := by
      rw [zadd_length, zadd_length]; omega
    simp only [dotExBil, hv, hrow, ih, List.map_cons, dotIntRef,
      zmax_eq_right_of_le hksZ hlenZ, Nat.max_eq_right (Nat.add_le_add_left h0 dY0),
      Nat.max_eq_right (Nat.add_le_add_left h1 dY1),
      Nat.max_eq_right (Nat.add_le_add_left h2 dY2), lift_self]
    congr 1
    simp only [lift, pscale_zadd, Nat.add_sub_add_left]
    ring

/-- Maximum row length of a matrix list. -/
def maxRowLen (M : List (List ℤ)) : ℕ :=
  M.foldl (fun acc r => max acc r.length) 0

/-- Maximum row count across all matrices in `Ms`. -/
def maxMatRow (Ms : List (List (List ℤ))) : ℕ :=
  Ms.foldl (fun acc M => max acc M.length) 0

/-- Maximum column count across all matrices in `Ms`. -/
def maxMatCol (Ms : List (List (List ℤ))) : ℕ :=
  Ms.foldl (fun acc M => max acc (maxRowLen M)) 0

/-- Force a `List (List ℤ)` elementwise to kernel literals before passing it to `k`. -/
def bindListListInt {α : Type*} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | a :: l, k => bindListInt a fun a' => bindListListInt l fun l' => k (a' :: l')

theorem bindListListInt_eq {α : Type*} : ∀ (l : List (List ℤ)) (k : List (List ℤ) → α),
    bindListListInt l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [bindListListInt, bindListInt_eq, bindListListInt_eq]

/-- Scale every entry of an exponent list by `m` (`[]` for `m = 0`). -/
def scaleKs (m : ℕ) (ks : List ℕ) : List ℕ :=
  if m = 0 then [] else ks.map (m * ·)

/-- Exact shape of `x^m` (and `maxShape` of `[x^0, …, x^m]`). -/
def powShape (x : HV) (m : ℕ) : List ℕ × ℕ × ℕ × ℕ :=
  (scaleKs m x.ks, m * x.d0, m * x.d1, m * x.d2)

/-- Lift a single value by one factor of `(ps, d0, d1, d2)` at `(2^s0, 2^s1, 2^s2)`. -/
def liftOneP (s0 s1 s2 d0 d1 d2 : ℕ) (ps : ℤ) (v : ℤ) : ℤ :=
  bindInt (if ps == 1 then v else v * ps) fun v0 =>
  bindInt (mul1p2 s0 d0 v0) fun v1 =>
  bindInt (mul1p2 s1 d1 v1) fun v2 =>
    mul1p2 s2 d2 v2

/-- Lift a single value by one factor of `(ps, sh)` at `(1, 1, 1)`. -/
def liftOne1P (sh : ℕ) (ps : ℤ) (v : ℤ) : ℤ :=
  intShl (if ps == 1 then v else v * ps) sh

/-- Precompute lifted power tables `[L_0, …, L_maxDeg]`, where `L_m` is `[x^0, …, x^m]`
lifted to `powShape x m` at `(2^s0, 2^s1, 2^s2)`. -/
def liftPowsS (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) (maxDeg : ℕ) : List (List ℤ) :=
  bindInt (pscale P [] x.ks) fun ps =>
  let rec go (cur : List ℤ) (curPow : ℤ) : ℕ → List (List ℤ)
    | 0 => []
    | k + 1 =>
      bindListInt (cur.map (liftOneP s0 s1 s2 x.d0 x.d1 x.d2 ps)) fun lifted =>
      bindInt (curPow * x.v) fun nxtPow =>
      bindListInt (lifted ++ [nxtPow]) fun nxt =>
        nxt :: go nxt nxtPow k
  [1] :: go [1] 1 maxDeg

/-- Precompute lifted power tables `[L_0, …, L_maxDeg]` at `(1, 1, 1)`. -/
def liftPows1 (P : List ℕ) (x : HV) (maxDeg : ℕ) : List (List ℤ) :=
  bindInt (pscale P [] x.ks) fun ps =>
  bindNat (x.d0 + x.d1 + x.d2) fun sh =>
  let rec go (cur : List ℤ) (curPow : ℤ) : ℕ → List (List ℤ)
    | 0 => []
    | k + 1 =>
      bindListInt (cur.map (liftOne1P sh ps)) fun lifted =>
      bindInt (curPow * x.v) fun nxtPow =>
      bindListInt (lifted ++ [nxtPow]) fun nxt =>
        nxt :: go nxt nxtPow k
  [1] :: go [1] 1 maxDeg

private theorem scaleKs_getD (m : ℕ) (ks : List ℕ) (j : ℕ) :
    (scaleKs m ks).getD j 0 = m * ks.getD j 0 := by
  unfold scaleKs
  split_ifs with hm
  · subst hm; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases ks[j]? <;> simp

private theorem scaleKs_length_le (m : ℕ) (ks : List ℕ) :
    (scaleKs m ks).length ≤ ks.length := by
  unfold scaleKs; split_ifs <;> simp

private theorem zadd_scaleKs (m : ℕ) (ks : List ℕ) :
    zadd (scaleKs m ks) ks = scaleKs (m + 1) ks := by
  unfold scaleKs
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zadd]
    induction ks with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by omega, ih⟩
  · simp only [hm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    induction ks with
    | nil => rfl
    | cons a l ih => simp [zadd, ih]; ring

private theorem liftOneP_eq (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) (v : ℤ) :
    liftOneP s0 s1 s2 x.d0 x.d1 x.d2 (pscale P [] x.ks) v =
      v * pscale P [] x.ks * (1 + ((2 ^ s0 : ℕ) : ℤ)) ^ x.d0 *
        (1 + ((2 ^ s1 : ℕ) : ℤ)) ^ x.d1 * (1 + ((2 ^ s2 : ℕ) : ℤ)) ^ x.d2 := by
  unfold liftOneP
  simp only [bindInt_eq, mul1p2_eq]
  split_ifs with h
  · rw [beq_iff_eq] at h; rw [h, mul_one]
  · rfl

private theorem liftOne1P_eq (P : List ℕ) (x : HV) (v : ℤ) :
    liftOne1P (x.d0 + x.d1 + x.d2) (pscale P [] x.ks) v =
      v * pscale P [] x.ks * (1 + (1 : ℤ)) ^ x.d0 *
        (1 + (1 : ℤ)) ^ x.d1 * (1 + (1 : ℤ)) ^ x.d2 := by
  unfold liftOne1P
  rw [intShl_eq]
  have hp : ((2 ^ (x.d0 + x.d1 + x.d2) : ℕ) : ℤ) =
      (1 + (1 : ℤ)) ^ x.d0 * (1 + (1 : ℤ)) ^ x.d1 * (1 + (1 : ℤ)) ^ x.d2 := by
    rw [pow_add, pow_add]; norm_num
  rw [hp]
  split_ifs with h
  · rw [beq_iff_eq] at h; rw [h, mul_one]; ring
  · ring

private theorem pow_hv_val (P : List ℕ) (b0 b1 b2 : ℤ) (x : Ex) :
    ∀ (m : ℕ),
      let hx := hv P b0 b1 b2 x
      ((powsEx x m).map (hv P b0 b1 b2)).getD m hvZero =
        ⟨hx.v ^ m, scaleKs m hx.ks, m * hx.d0, m * hx.d1, m * hx.d2⟩
  | 0 => by simp [powsEx, hv, scaleKs]
  | m + 1 => by
    have hgo : ∀ (cur : Ex) (k : ℕ),
        ((powsEx.go x cur k).map (hv P b0 b1 b2)).getD k hvZero = hvZero ∧
        ∀ j < k, ((powsEx.go x cur k).map (hv P b0 b1 b2)).getD j hvZero =
          ⟨(hv P b0 b1 b2 cur).v * (hv P b0 b1 b2 x).v ^ (j + 1),
            zadd (hv P b0 b1 b2 cur).ks (scaleKs (j + 1) (hv P b0 b1 b2 x).ks),
            (hv P b0 b1 b2 cur).d0 + (j + 1) * (hv P b0 b1 b2 x).d0,
            (hv P b0 b1 b2 cur).d1 + (j + 1) * (hv P b0 b1 b2 x).d1,
            (hv P b0 b1 b2 cur).d2 + (j + 1) * (hv P b0 b1 b2 x).d2⟩ := by
      intro cur k
      induction k generalizing cur with
      | zero => exact ⟨rfl, fun _ h => by omega⟩
      | succ k ih =>
        obtain ⟨_, h2⟩ := ih (.mul cur x)
        refine ⟨by rw [powsEx.go, List.map_cons, List.getD_cons_succ]; exact (ih (.mul cur x)).1,
          fun j hj => ?_⟩
        cases j with
        | zero => simp [powsEx.go, hv, scaleKs]
        | succ j =>
          have h := h2 j (by omega)
          simp only [powsEx.go, List.map_cons, List.getD_cons_succ, h, hv]
          have hks : zadd (zadd (hv P b0 b1 b2 cur).ks (hv P b0 b1 b2 x).ks)
              (scaleKs (j + 1) (hv P b0 b1 b2 x).ks) =
              zadd (hv P b0 b1 b2 cur).ks (scaleKs (j + 2) (hv P b0 b1 b2 x).ks) := by
            have hassoc : ∀ a b c : List ℕ, zadd (zadd a b) c = zadd a (zadd b c) := fun a b c => by
              induction a generalizing b c with
              | nil => cases b <;> rfl
              | cons u a ih' =>
                cases b with
                | nil => cases c <;> rfl
                | cons v b =>
                  cases c with
                  | nil => rfl
                  | cons w c => simp [zadd, ih', Nat.add_assoc]
            have hcomm : ∀ a b : List ℕ, zadd a b = zadd b a := fun a b => by
              induction a generalizing b with
              | nil => cases b <;> rfl
              | cons u a ih' =>
                cases b with
                | nil => rfl
                | cons v b => simp [zadd, ih', Nat.add_comm]
            rw [hassoc, hcomm (hv P b0 b1 b2 x).ks, zadd_scaleKs]
          rw [HV.mk.injEq]
          exact ⟨by ring, hks, by ring, by ring, by ring⟩
    have h := (hgo (.c 1 []) (m + 1)).2 m (by omega)
    simpa [powsEx, hv, zadd] using h

private theorem powsEx_take_eq (x : Ex) : ∀ (n m : ℕ), m ≤ n →
    (powsEx x n).take (m + 1) = powsEx x m := by
  have hgo : ∀ (cur : Ex) (k j : ℕ), j ≤ k →
      (powsEx.go x cur k).take j = powsEx.go x cur j := by
    intro cur k
    induction k generalizing cur with
    | zero => intro j hj; cases Nat.eq_zero_of_le_zero hj; rfl
    | succ k ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j => simp [powsEx.go, ih (.mul cur x) j (by omega)]
  intro n m hm
  cases n with
  | zero => cases Nat.eq_zero_of_le_zero hm; rfl
  | succ n =>
    cases m with
    | zero => simp [powsEx]
    | succ m => simp [powsEx, hgo (.c 1 []) (n + 1) (m + 1) hm]

private theorem powsEx_succ_eq (x : Ex) (m : ℕ) :
    powsEx x (m + 1) = powsEx x m ++ [((powsEx x (m + 1)).getD (m + 1) exZero)] := by
  have hgo : ∀ (cur : Ex) (k : ℕ),
      powsEx.go x cur (k + 1) =
        powsEx.go x cur k ++ [(powsEx.go x cur (k + 1)).getD k exZero] := by
    intro cur k
    induction k generalizing cur with
    | zero => simp [powsEx.go]
    | succ k ih =>
      simp only [powsEx.go, List.getD_cons_succ, List.cons_append]
      exact congrArg _ (ih (.mul cur x))
  cases m with
  | zero => simp [powsEx, powsEx.go]
  | succ m =>
    simp only [powsEx, List.getD_cons_succ, List.cons_append]
    exact congrArg _ (hgo (.c 1 []) (m + 1))

private theorem maxShape_pows_eq (P : List ℕ) (b0 b1 b2 : ℤ) (x : Ex) : ∀ m : ℕ,
    maxShape ((powsEx x m).map (hv P b0 b1 b2)) = powShape (hv P b0 b1 b2 x) m
  | 0 => by simp [powsEx, maxShape, powShape, scaleKs, hv]
  | m + 1 => by
    have ih := maxShape_pows_eq P b0 b1 b2 x m
    have hsplit : ((powsEx x (m + 1)).map (hv P b0 b1 b2)) =
        (powsEx x m).map (hv P b0 b1 b2) ++
          [((powsEx x (m + 1)).map (hv P b0 b1 b2)).getD (m + 1) hvZero] := by
      have h := congrArg (List.map (hv P b0 b1 b2)) (powsEx_succ_eq x m)
      rw [List.map_append, List.map_singleton] at h
      have hgd : ((powsEx x (m + 1)).map (hv P b0 b1 b2)).getD (m + 1) hvZero =
          hv P b0 b1 b2 ((powsEx x (m + 1)).getD (m + 1) exZero) := by
        rw [show hvZero = hv P b0 b1 b2 exZero from rfl, map_getD]
      rw [hgd]; exact h
    have hmax_app : ∀ (l : List HV) (y : HV), l ≠ [] →
        maxShape (l ++ [y]) =
          (zmax (maxShape l).1 y.ks, max (maxShape l).2.1 y.d0,
           max (maxShape l).2.2.1 y.d1, max (maxShape l).2.2.2 y.d2) := by
      intro l y hl
      induction l with
      | nil => exact absurd rfl hl
      | cons a l ih' =>
        cases l with
        | nil => simp [maxShape, bindShape_eq]
        | cons b l' =>
          have hne : b :: l' ≠ [] := List.cons_ne_nil _ _
          have hrec := ih' hne
          rw [List.cons_append, maxShape, bindShape_eq, hrec]
          · have hzassoc : ∀ u v w : List ℕ, zmax u (zmax v w) = zmax (zmax u v) w := by
              intro u v w
              induction u generalizing v w with
              | nil => simp [zmax]
              | cons p u ihu =>
                cases v with
                | nil => simp [zmax]
                | cons q v =>
                  cases w with
                  | nil => simp [zmax]
                  | cons r w => simp [zmax, ihu, Nat.max_assoc]
            cases l' <;> simp [maxShape, bindShape_eq, hzassoc, Nat.max_assoc]
          · simp
    have hne : (powsEx x m).map (hv P b0 b1 b2) ≠ [] := by
      cases m <;> simp [powsEx]
    rw [hsplit, hmax_app _ _ hne, ih, pow_hv_val]
    set hx := hv P b0 b1 b2 x
    have hks : zmax (scaleKs m hx.ks) (scaleKs (m + 1) hx.ks) = scaleKs (m + 1) hx.ks :=
      zmax_eq_right_of_le
        (fun j => by rw [scaleKs_getD, scaleKs_getD]; exact Nat.mul_le_mul_right _ (Nat.le_succ m))
        (by
          unfold scaleKs
          by_cases hm : m = 0 <;> simp [hm])
    simp only [powShape, hks, Nat.max_eq_right (Nat.mul_le_mul_right hx.d0 (Nat.le_succ m)),
      Nat.max_eq_right (Nat.mul_le_mul_right hx.d1 (Nat.le_succ m)),
      Nat.max_eq_right (Nat.mul_le_mul_right hx.d2 (Nat.le_succ m))]

private theorem pscale_scaleKs_step (P : List ℕ) (m : ℕ) (ks : List ℕ) :
    pscale P (scaleKs m ks) (scaleKs (m + 1) ks) = pscale P [] ks := by
  rw [pscale_eq, pscale_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [scaleKs_getD, scaleKs_getD, List.getD_nil, Nat.sub_zero]
  congr 1; rw [Nat.succ_mul]; omega

private theorem lift_pow_step (P : List ℕ) (b0 b1 b2 : ℤ) (x : HV) (m : ℕ) (y : HV)
    (hyk : ∀ j, y.ks.getD j 0 ≤ (scaleKs m x.ks).getD j 0)
    (hy0 : y.d0 ≤ m * x.d0) (hy1 : y.d1 ≤ m * x.d1) (hy2 : y.d2 ≤ m * x.d2) :
    lift P b0 b1 b2 y (scaleKs (m + 1) x.ks) ((m + 1) * x.d0) ((m + 1) * x.d1) ((m + 1) * x.d2) =
      lift P b0 b1 b2 y (scaleKs m x.ks) (m * x.d0) (m * x.d1) (m * x.d2) *
        (pscale P [] x.ks * (1 + b0) ^ x.d0 * (1 + b1) ^ x.d1 * (1 + b2) ^ x.d2) := by
  simp only [lift]
  have hps : pscale P y.ks (scaleKs (m + 1) x.ks) =
      pscale P y.ks (scaleKs m x.ks) * pscale P [] x.ks := by
    rw [pscale_eq, pscale_eq, pscale_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add]; congr 1
    have h1 := hyk j
    rw [scaleKs_getD, scaleKs_getD, List.getD_nil, Nat.sub_zero]
    rw [scaleKs_getD] at h1
    rw [Nat.succ_mul]; omega
  rw [hps, show (m + 1) * x.d0 - y.d0 = (m * x.d0 - y.d0) + x.d0 by rw [Nat.succ_mul]; omega,
      show (m + 1) * x.d1 - y.d1 = (m * x.d1 - y.d1) + x.d1 by rw [Nat.succ_mul]; omega,
      show (m + 1) * x.d2 - y.d2 = (m * x.d2 - y.d2) + x.d2 by rw [Nat.succ_mul]; omega,
      pow_add, pow_add, pow_add]
  ring

private theorem liftPowsS_getD (P : List ℕ) (s0 s1 s2 : ℕ) (x : Ex) (maxDeg m : ℕ)
    (hm : m ≤ maxDeg) :
    let b0 : ℤ := ((2 ^ s0 : ℕ) : ℤ)
    let b1 : ℤ := ((2 ^ s1 : ℕ) : ℤ)
    let b2 : ℤ := ((2 ^ s2 : ℕ) : ℤ)
    let hx := hv P b0 b1 b2 x
    let sh := powShape hx m
    (liftPowsS P s0 s1 s2 hx maxDeg).getD m [] =
      liftValsS P s0 s1 s2 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
        (((powsEx x maxDeg).take (m + 1)).map (hv P b0 b1 b2)) := by
  intro b0 b1 b2 hx sh
  have hgo : ∀ (d k : ℕ) (cur : List ℤ) (curPow : ℤ),
      cur = liftValsS P s0 s1 s2 (scaleKs d hx.ks) (d * hx.d0) (d * hx.d1) (d * hx.d2)
        ((powsEx x d).map (hv P b0 b1 b2)) →
      curPow = hx.v ^ d →
      ∀ j ≤ k,
        (cur :: liftPowsS.go s0 s1 s2 hx (pscale P [] hx.ks) cur curPow k).getD j [] =
          liftValsS P s0 s1 s2 (scaleKs (d + j) hx.ks) ((d + j) * hx.d0)
            ((d + j) * hx.d1) ((d + j) * hx.d2)
            ((powsEx x (d + j)).map (hv P b0 b1 b2)) := by
    intro d k
    induction k generalizing d with
    | zero =>
      intro cur _ hcur _ j hj
      have : j = 0 := by omega
      subst this; simpa
    | succ k ih =>
      intro cur curPow hcur hpow j hj
      cases j with
      | zero => simpa
      | succ j =>
        simp only [liftPowsS.go, bindListInt_eq, bindInt_eq, List.getD_cons_succ]
        have hdom : ShapeDom (scaleKs d hx.ks) (d * hx.d0) (d * hx.d1) (d * hx.d2)
            ((powsEx x d).map (hv P b0 b1 b2)) := by
          have := maxShape_dom ((powsEx x d).map (hv P b0 b1 b2))
          rwa [maxShape_pows_eq P b0 b1 b2 x d] at this
        have hlift : cur.map (liftOneP s0 s1 s2 hx.d0 hx.d1 hx.d2 (pscale P [] hx.ks)) =
            liftValsS P s0 s1 s2 (scaleKs (d + 1) hx.ks) ((d + 1) * hx.d0)
              ((d + 1) * hx.d1) ((d + 1) * hx.d2)
              ((powsEx x d).map (hv P b0 b1 b2)) := by
          rw [hcur, liftValsS_eq, liftValsS_eq, List.map_map]
          refine List.map_congr_left fun y hy => ?_
          obtain ⟨hk', _, h0', h1', h2'⟩ := hdom y hy
          simp only [Function.comp_apply, liftOneP_eq]
          have := lift_pow_step P b0 b1 b2 hx d y hk' h0' h1' h2'
          rw [this]; ring
        have hnext : cur.map (liftOneP s0 s1 s2 hx.d0 hx.d1 hx.d2 (pscale P [] hx.ks)) ++
              [curPow * hx.v] =
            liftValsS P s0 s1 s2 (scaleKs (d + 1) hx.ks) ((d + 1) * hx.d0)
              ((d + 1) * hx.d1) ((d + 1) * hx.d2)
              ((powsEx x (d + 1)).map (hv P b0 b1 b2)) := by
          rw [hlift, powsEx_succ_eq x d, List.map_append, List.map_singleton,
            liftValsS_eq, liftValsS_eq, List.map_append, List.map_singleton]
          congr 1; congr 1
          have hv' : hv P b0 b1 b2 ((powsEx x (d + 1)).getD (d + 1) exZero) =
              ⟨hx.v ^ (d + 1), scaleKs (d + 1) hx.ks, (d + 1) * hx.d0, (d + 1) * hx.d1,
                (d + 1) * hx.d2⟩ := by
            have h1 := pow_hv_val P b0 b1 b2 x (d + 1)
            rwa [show hvZero = hv P b0 b1 b2 exZero from rfl, map_getD] at h1
          rw [hv', lift_self, hpow]; ring
        have hpow' : curPow * hx.v = hx.v ^ (d + 1) := by rw [hpow]; ring
        have := ih (d + 1) _ _ hnext hpow' j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  rw [powsEx_take_eq x maxDeg m hm]
  unfold liftPowsS
  simp only [bindInt_eq]
  have h0 : ([1] : List ℤ) =
      liftValsS P s0 s1 s2 (scaleKs 0 hx.ks) (0 * hx.d0) (0 * hx.d1) (0 * hx.d2)
        ((powsEx x 0).map (hv P b0 b1 b2)) := by
    simp [powsEx, liftValsS, liftS_eq, hv, scaleKs, lift, pscale_eq, bindInt_eq]
  have h := hgo 0 maxDeg [1] 1 h0 (by simp) m hm
  simpa [sh, powShape] using h

private theorem liftPows1_getD (P : List ℕ) (x : Ex) (maxDeg m : ℕ) (hm : m ≤ maxDeg) :
    let hx := hv P 1 1 1 x
    let sh := powShape hx m
    (liftPows1 P hx maxDeg).getD m [] =
      liftVals1 P sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
        (((powsEx x maxDeg).take (m + 1)).map (hv P 1 1 1)) := by
  intro hx sh
  have hgo : ∀ (d k : ℕ) (cur : List ℤ) (curPow : ℤ),
      cur = liftVals1 P (scaleKs d hx.ks) (d * hx.d0) (d * hx.d1) (d * hx.d2)
        ((powsEx x d).map (hv P 1 1 1)) →
      curPow = hx.v ^ d →
      ∀ j ≤ k,
        (cur :: liftPows1.go hx (pscale P [] hx.ks) (hx.d0 + hx.d1 + hx.d2) cur curPow k).getD j
          [] =
          liftVals1 P (scaleKs (d + j) hx.ks) ((d + j) * hx.d0)
            ((d + j) * hx.d1) ((d + j) * hx.d2)
            ((powsEx x (d + j)).map (hv P 1 1 1)) := by
    intro d k
    induction k generalizing d with
    | zero =>
      intro cur _ hcur _ j hj
      have : j = 0 := by omega
      subst this; simpa
    | succ k ih =>
      intro cur curPow hcur hpow j hj
      cases j with
      | zero => simpa
      | succ j =>
        simp only [liftPows1.go, bindListInt_eq, bindInt_eq, List.getD_cons_succ]
        have hdom : ShapeDom (scaleKs d hx.ks) (d * hx.d0) (d * hx.d1) (d * hx.d2)
            ((powsEx x d).map (hv P 1 1 1)) := by
          have := maxShape_dom ((powsEx x d).map (hv P 1 1 1))
          rwa [maxShape_pows_eq P 1 1 1 x d] at this
        have hlift : cur.map (liftOne1P (hx.d0 + hx.d1 + hx.d2) (pscale P [] hx.ks)) =
            liftVals1 P (scaleKs (d + 1) hx.ks) ((d + 1) * hx.d0)
              ((d + 1) * hx.d1) ((d + 1) * hx.d2)
              ((powsEx x d).map (hv P 1 1 1)) := by
          rw [hcur, liftVals1_eq, liftVals1_eq, List.map_map]
          refine List.map_congr_left fun y hy => ?_
          obtain ⟨hk', _, h0', h1', h2'⟩ := hdom y hy
          simp only [Function.comp_apply, liftOne1P_eq]
          have := lift_pow_step P 1 1 1 hx d y hk' h0' h1' h2'
          rw [this]; ring
        have hnext : cur.map (liftOne1P (hx.d0 + hx.d1 + hx.d2) (pscale P [] hx.ks)) ++
              [curPow * hx.v] =
            liftVals1 P (scaleKs (d + 1) hx.ks) ((d + 1) * hx.d0)
              ((d + 1) * hx.d1) ((d + 1) * hx.d2)
              ((powsEx x (d + 1)).map (hv P 1 1 1)) := by
          rw [hlift, powsEx_succ_eq x d, List.map_append, List.map_singleton,
            liftVals1_eq, liftVals1_eq, List.map_append, List.map_singleton]
          congr 1; congr 1
          have hv' : hv P 1 1 1 ((powsEx x (d + 1)).getD (d + 1) exZero) =
              ⟨hx.v ^ (d + 1), scaleKs (d + 1) hx.ks, (d + 1) * hx.d0, (d + 1) * hx.d1,
                (d + 1) * hx.d2⟩ := by
            have h1 := pow_hv_val P 1 1 1 x (d + 1)
            rwa [show hvZero = hv P 1 1 1 exZero from rfl, map_getD] at h1
          rw [hv', lift_self, hpow]; ring
        have hpow' : curPow * hx.v = hx.v ^ (d + 1) := by rw [hpow]; ring
        have := ih (d + 1) _ _ hnext hpow' j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  rw [powsEx_take_eq x maxDeg m hm]
  unfold liftPows1
  simp only [bindInt_eq, bindNat_eq]
  have h0 : ([1] : List ℤ) =
      liftVals1 P (scaleKs 0 hx.ks) (0 * hx.d0) (0 * hx.d1) (0 * hx.d2)
        ((powsEx x 0).map (hv P 1 1 1)) := by
    simp [powsEx, liftVals1, lift1_eq, hv, scaleKs, lift, pscale_eq, bindInt_eq]
  have h := hgo 0 maxDeg [1] 1 h0 (by simp) m hm
  simpa [sh, powShape] using h

private theorem maxRowLen_ge_fex (M : List (List ℤ)) : ∀ r ∈ M, r.length ≤ maxRowLen M := by
  unfold maxRowLen
  have hgo : ∀ (acc : ℕ) (l : List (List ℤ)),
      acc ≤ l.foldl (fun a r => max a r.length) acc ∧
      ∀ r ∈ l, r.length ≤ l.foldl (fun a r => max a r.length) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons r l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc r.length)
      refine ⟨(le_max_left _ _).trans h1, fun r' hr' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr''
      · exact (le_max_right _ _).trans h1
      · exact h2 r' hr''
  exact (hgo 0 M).2

private theorem maxMatRow_ge_fex (Ms : List (List (List ℤ))) :
    ∀ M ∈ Ms, M.length ≤ maxMatRow Ms := by
  unfold maxMatRow
  have hgo : ∀ (acc : ℕ) (l : List (List (List ℤ))),
      acc ≤ l.foldl (fun a M => max a M.length) acc ∧
      ∀ M ∈ l, M.length ≤ l.foldl (fun a M => max a M.length) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons M l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc M.length)
      refine ⟨(le_max_left _ _).trans h1, fun M' hM' => ?_⟩
      rcases List.mem_cons.mp hM' with rfl | hM''
      · exact (le_max_right _ _).trans h1
      · exact h2 M' hM''
  exact (hgo 0 Ms).2

private theorem maxMatCol_ge_fex (Ms : List (List (List ℤ))) :
    ∀ M ∈ Ms, maxRowLen M ≤ maxMatCol Ms := by
  unfold maxMatCol
  have hgo : ∀ (acc : ℕ) (l : List (List (List ℤ))),
      acc ≤ l.foldl (fun a M => max a (maxRowLen M)) acc ∧
      ∀ M ∈ l, maxRowLen M ≤ l.foldl (fun a M => max a (maxRowLen M)) acc := fun acc l => by
    induction l generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons M l ih =>
      obtain ⟨h1, h2⟩ := ih (max acc (maxRowLen M))
      refine ⟨(le_max_left _ _).trans h1, fun M' hM' => ?_⟩
      rcases List.mem_cons.mp hM' with rfl | hM''
      · exact (le_max_right _ _).trans h1
      · exact h2 M' hM''
  exact (hgo 0 Ms).2

/-- Strict `∑_k bil(M_k, x, y) * H_k` in `HV` at `(2^s0, 2^s1, 2^s2)` using precomputed
lifted power tables `liftPowsS` (zero per-matrix `mul1p2` lifts). -/
def g3HVS (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (Ms : List (List (List ℤ))) : HV :=
  bindNat (maxMatRow Ms - 1) fun mx =>
  bindNat (maxMatCol Ms - 1) fun my =>
  bindListListInt (liftPowsS P s0 s1 s2 x mx) fun xtab =>
  bindListListInt (liftPowsS P s0 s1 s2 y my) fun ytab =>
  bindListHV (legListHVS P i2 s0 s1 s2 x y z Ms.length) fun hs =>
  let rec loop : List (List (List ℤ)) → List HV → HV
    | [], _ => hvZero
    | _, [] => hvZero
    | [M], h :: _ =>
      bindNat M.length fun l1 =>
      bindNat (maxRowLen M) fun l2 =>
      if l1 = 0 ∨ l2 = 0 then hvZero
      else
        bindShape (powShape x (l1 - 1)) fun ksX dX0 dX1 dX2 =>
        bindShape (powShape y (l2 - 1)) fun ksY dY0 dY1 dY2 =>
        bindListInt (M.map fun row => dotInt row (ytab.getD (l2 - 1) [])) fun rvals =>
        bindHV ⟨dotInt rvals (xtab.getD (l1 - 1) []),
          zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩ fun b =>
          mulHV b h
    | M :: M' :: rest, h :: hs' =>
      bindHV (loop (M' :: rest) hs') fun tail =>
      bindNat M.length fun l1 =>
      bindNat (maxRowLen M) fun l2 =>
      if l1 = 0 ∨ l2 = 0 then addHVS P s0 s1 s2 hvZero tail
      else
        bindShape (powShape x (l1 - 1)) fun ksX dX0 dX1 dX2 =>
        bindShape (powShape y (l2 - 1)) fun ksY dY0 dY1 dY2 =>
        bindListInt (M.map fun row => dotInt row (ytab.getD (l2 - 1) [])) fun rvals =>
        bindHV ⟨dotInt rvals (xtab.getD (l1 - 1) []),
          zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩ fun b =>
        bindHV (mulHV b h) fun term =>
          addHVS P s0 s1 s2 term tail
  loop Ms hs

/-- Strict `∑_k bil(M_k, x, y) * H_k` for `e.abs` at `(1, 1, 1)`. -/
def g3Abs1 (P : List ℕ) (i2 : ℕ) (x y z : HV) (Ms : List (List (List ℤ))) : HV :=
  bindNat (maxMatRow Ms - 1) fun mx =>
  bindNat (maxMatCol Ms - 1) fun my =>
  bindListListInt (liftPows1 P x mx) fun xtab =>
  bindListListInt (liftPows1 P y my) fun ytab =>
  bindListHV (legListAbs1 P i2 x y z Ms.length) fun hs =>
  let rec loop : List (List (List ℤ)) → List HV → HV
    | [], _ => hvZero
    | _, [] => hvZero
    | [M], h :: _ =>
      bindNat M.length fun l1 =>
      bindNat (maxRowLen M) fun l2 =>
      if l1 = 0 ∨ l2 = 0 then hvZero
      else
        bindShape (powShape x (l1 - 1)) fun ksX dX0 dX1 dX2 =>
        bindShape (powShape y (l2 - 1)) fun ksY dY0 dY1 dY2 =>
        bindListInt (M.map fun row =>
          dotInt (row.map fun c => (c.natAbs : ℤ)) (ytab.getD (l2 - 1) [])) fun rvals =>
        bindHV ⟨dotInt rvals (xtab.getD (l1 - 1) []),
          zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩ fun b =>
          mulHV b h
    | M :: M' :: rest, h :: hs' =>
      bindHV (loop (M' :: rest) hs') fun tail =>
      bindNat M.length fun l1 =>
      bindNat (maxRowLen M) fun l2 =>
      if l1 = 0 ∨ l2 = 0 then addHV1 P hvZero tail
      else
        bindShape (powShape x (l1 - 1)) fun ksX dX0 dX1 dX2 =>
        bindShape (powShape y (l2 - 1)) fun ksY dY0 dY1 dY2 =>
        bindListInt (M.map fun row =>
          dotInt (row.map fun c => (c.natAbs : ℤ)) (ytab.getD (l2 - 1) [])) fun rvals =>
        bindHV ⟨dotInt rvals (xtab.getD (l1 - 1) []),
          zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩ fun b =>
        bindHV (mulHV b h) fun term =>
          addHV1 P term tail
  loop Ms hs

/-- Reference `Ex` for `g3`. -/
def g3Ex (P : List ℕ) (i2 : ℕ) (x y z : Ex) (Ms : List (List (List ℤ))) : Ex :=
  let xp := powsEx x (maxMatRow Ms - 1)
  let yp := powsEx y (maxMatCol Ms - 1)
  let hs := legListEx P i2 x y z Ms.length
  let rec loop : List (List (List ℤ)) → List Ex → Ex
    | [], _ => exZero
    | _, [] => exZero
    | [M], h :: _ =>
      let l1 := M.length
      let l2 := maxRowLen M
      if l1 = 0 ∨ l2 = 0 then exZero
      else
        let xslice := xp.take l1
        let yslice := yp.take l2
        let shX := maxShape (xslice.map (hv P 1 1 1))
        let shY := maxShape (yslice.map (hv P 1 1 1))
        .mul (dotExBil M xslice yslice
          (padEx shX.1 shX.2.1 shX.2.2.1 shX.2.2.2)
          (padEx shY.1 shY.2.1 shY.2.2.1 shY.2.2.2)) h
    | M :: M' :: rest, h :: hs' =>
      let tail := loop (M' :: rest) hs'
      let l1 := M.length
      let l2 := maxRowLen M
      if l1 = 0 ∨ l2 = 0 then .add exZero tail
      else
        let xslice := xp.take l1
        let yslice := yp.take l2
        let shX := maxShape (xslice.map (hv P 1 1 1))
        let shY := maxShape (yslice.map (hv P 1 1 1))
        .add (.mul (dotExBil M xslice yslice
          (padEx shX.1 shX.2.1 shX.2.2.1 shX.2.2.2)
          (padEx shY.1 shY.2.1 shY.2.2.1 shY.2.2.2)) h) tail
  loop Ms hs

private theorem g3HVS_loop_eq (P : List ℕ) (s0 s1 s2 : ℕ) (x y : Ex) (mx my : ℕ) :
    let b0 : ℤ := ((2 ^ s0 : ℕ) : ℤ)
    let b1 : ℤ := ((2 ^ s1 : ℕ) : ℤ)
    let b2 : ℤ := ((2 ^ s2 : ℕ) : ℤ)
    ∀ (Ms : List (List (List ℤ))) (hs : List Ex),
      (∀ M ∈ Ms, M.length ≤ mx + 1 ∧ maxRowLen M ≤ my + 1) →
      g3HVS.loop P s0 s1 s2 (hv P b0 b1 b2 x) (hv P b0 b1 b2 y)
          (liftPowsS P s0 s1 s2 (hv P b0 b1 b2 x) mx)
          (liftPowsS P s0 s1 s2 (hv P b0 b1 b2 y) my)
          Ms (hs.map (hv P b0 b1 b2)) =
        hv P b0 b1 b2 (g3Ex.loop P (powsEx x mx) (powsEx y my) Ms hs) := by
  intro b0 b1 b2 Ms hs hbnd
  induction Ms generalizing hs with
  | nil => rfl
  | cons M rest ih =>
    cases hs with
    | nil => rfl
    | cons h hs' =>
      obtain ⟨hMr, hMc⟩ := hbnd M (by simp)
      have hbil_fn : ¬(M.length = 0 ∨ maxRowLen M = 0) →
          (⟨dotInt (M.map fun row =>
              dotInt row ((liftPowsS P s0 s1 s2 (hv P b0 b1 b2 y) my).getD (maxRowLen M - 1) []))
            ((liftPowsS P s0 s1 s2 (hv P b0 b1 b2 x) mx).getD (M.length - 1) []),
            zadd (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).1
                 (powShape (hv P b0 b1 b2 x) (M.length - 1)).1,
            (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.1 +
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.1,
            (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.2.1 +
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.2.1,
            (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.2.2 +
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.2.2⟩ : HV) =
          hv P b0 b1 b2 (dotExBil M ((powsEx x mx).take M.length)
            ((powsEx y my).take (maxRowLen M))
            (padEx (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.2.1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.2.2)
            (padEx (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.2.1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.2.2)) := by
        intro hl
        push Not at hl
        have hmX : M.length - 1 + 1 = M.length := by omega
        have hmY : maxRowLen M - 1 + 1 = maxRowLen M := by omega
        have hpx : (liftPowsS P s0 s1 s2 (hv P b0 b1 b2 x) mx).getD (M.length - 1) [] =
            liftValsS P s0 s1 s2
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).1
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.1
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.2.1
              (powShape (hv P b0 b1 b2 x) (M.length - 1)).2.2.2
              (((powsEx x mx).take M.length).map (hv P b0 b1 b2)) := by
          have h1 := liftPowsS_getD P s0 s1 s2 x mx (M.length - 1) (by omega)
          rw [hmX] at h1; exact h1
        have hpy : (liftPowsS P s0 s1 s2 (hv P b0 b1 b2 y) my).getD (maxRowLen M - 1) [] =
            liftValsS P s0 s1 s2
              (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).1
              (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.1
              (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.2.1
              (powShape (hv P b0 b1 b2 y) (maxRowLen M - 1)).2.2.2
              (((powsEx y my).take (maxRowLen M)).map (hv P b0 b1 b2)) := by
          have h1 := liftPowsS_getD P s0 s1 s2 y my (maxRowLen M - 1) (by omega)
          rw [hmY] at h1; exact h1
        set xs := (powsEx x mx).take M.length
        set ys := (powsEx y my).take (maxRowLen M)
        have hshX_eq : maxShape (xs.map (hv P 1 1 1)) =
            powShape (hv P b0 b1 b2 x) (M.length - 1) := by
          rw [← maxShape_hv_eq P b0 b1 b2 1 1 1 xs]
          have : xs = powsEx x (M.length - 1) := by
            simpa [xs, hmX] using powsEx_take_eq x mx (M.length - 1) (by omega)
          rw [this, maxShape_pows_eq]
        have hshY_eq : maxShape (ys.map (hv P 1 1 1)) =
            powShape (hv P b0 b1 b2 y) (maxRowLen M - 1) := by
          rw [← maxShape_hv_eq P b0 b1 b2 1 1 1 ys]
          have : ys = powsEx y (maxRowLen M - 1) := by
            simpa [ys, hmY] using powsEx_take_eq y my (maxRowLen M - 1) (by omega)
          rw [this, maxShape_pows_eq]
        rw [hpx, hpy, ← hshX_eq, ← hshY_eq]
        set shX := maxShape (xs.map (hv P 1 1 1))
        set shY := maxShape (ys.map (hv P 1 1 1))
        have hdomX : ShapeDom shX.1 shX.2.1 shX.2.2.1 shX.2.2.2 (xs.map (hv P b0 b1 b2)) := by
          rw [show shX = maxShape (xs.map (hv P b0 b1 b2)) from
            (maxShape_hv_eq P b0 b1 b2 1 1 1 xs).symm]
          exact maxShape_dom _
        have hdomY : ShapeDom shY.1 shY.2.1 shY.2.2.1 shY.2.2.2 (ys.map (hv P b0 b1 b2)) := by
          rw [show shY = maxShape (ys.map (hv P b0 b1 b2)) from
            (maxShape_hv_eq P b0 b1 b2 1 1 1 ys).symm]
          exact maxShape_dom _
        simp only [liftValsS_eq, List.map_map, dotInt_eq]
        simpa [Function.comp_def, b0, b1, b2, Nat.cast_pow] using
          (hv_dotExBil P b0 b1 b2 shX.1 shX.2.1 shX.2.2.1 shX.2.2.2
            shY.1 shY.2.1 shY.2.2.1 shY.2.2.2 ys hdomY M xs hdomX).symm
      cases rest with
      | nil =>
        simp only [g3HVS.loop, g3Ex.loop, List.map_cons, bindNat_eq, bindShape_eq,
          bindListInt_eq, bindHV_eq]
        split_ifs with hl
        · rfl
        · rw [hbil_fn hl]; rfl
      | cons M' rest' =>
        have hih := ih hs' (fun A hA => hbnd A (by simp [hA]))
        simp only [g3HVS.loop, g3Ex.loop, List.map_cons, bindNat_eq, bindShape_eq,
          bindListInt_eq, bindHV_eq] at hih ⊢
        rw [hih]
        split_ifs with hl
        · simp [addHVS, hv, bindListNat_eq, bindNat_eq, liftS_eq, b0, b1, b2, exZero, hvZero]
        · rw [hbil_fn hl]
          simp [addHVS, mulHV, hv, bindListNat_eq, bindNat_eq, liftS_eq, b0, b1, b2]

private theorem g3Abs1_loop_eq (P : List ℕ) (x y : Ex) (mx my : ℕ) :
    ∀ (Ms : List (List (List ℤ))) (hs : List Ex),
      (∀ M ∈ Ms, M.length ≤ mx + 1 ∧ maxRowLen M ≤ my + 1) →
      g3Abs1.loop P (hv P 1 1 1 x.abs) (hv P 1 1 1 y.abs)
          (liftPows1 P (hv P 1 1 1 x.abs) mx)
          (liftPows1 P (hv P 1 1 1 y.abs) my)
          Ms (hs.map fun e => hv P 1 1 1 e.abs) =
        hv P 1 1 1 (g3Ex.loop P (powsEx x mx) (powsEx y my) Ms hs).abs := by
  intro Ms hs hbnd
  induction Ms generalizing hs with
  | nil => rfl
  | cons M rest ih =>
    cases hs with
    | nil => rfl
    | cons h hs' =>
      obtain ⟨hMr, hMc⟩ := hbnd M (by simp)
      have hbil_fn : ¬(M.length = 0 ∨ maxRowLen M = 0) →
          (⟨dotInt (M.map fun row =>
              dotInt (row.map fun c => (c.natAbs : ℤ))
                ((liftPows1 P (hv P 1 1 1 y.abs) my).getD (maxRowLen M - 1) []))
            ((liftPows1 P (hv P 1 1 1 x.abs) mx).getD (M.length - 1) []),
            zadd (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).1
                 (powShape (hv P 1 1 1 x.abs) (M.length - 1)).1,
            (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.1 +
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.1,
            (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.2.1 +
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.2.1,
            (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.2.2 +
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.2.2⟩ : HV) =
          hv P 1 1 1 (dotExBil M ((powsEx x mx).take M.length)
            ((powsEx y my).take (maxRowLen M))
            (padEx (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.2.1
              (maxShape (((powsEx x mx).take M.length).map (hv P 1 1 1))).2.2.2)
            (padEx (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.2.1
              (maxShape (((powsEx y my).take (maxRowLen M)).map (hv P 1 1 1))).2.2.2)).abs := by
        intro hl
        push Not at hl
        have hmX : M.length - 1 + 1 = M.length := by omega
        have hmY : maxRowLen M - 1 + 1 = maxRowLen M := by omega
        set xs := (powsEx x mx).take M.length
        set ys := (powsEx y my).take (maxRowLen M)
        have hpx : (liftPows1 P (hv P 1 1 1 x.abs) mx).getD (M.length - 1) [] =
            liftVals1 P
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).1
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.1
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.2.1
              (powShape (hv P 1 1 1 x.abs) (M.length - 1)).2.2.2
              ((xs.map Ex.abs).map (hv P 1 1 1)) := by
          have := liftPows1_getD P x.abs mx (M.length - 1) (by omega)
          rw [hmX, ← powsEx_abs, ← List.map_take] at this
          exact this
        have hpy : (liftPows1 P (hv P 1 1 1 y.abs) my).getD (maxRowLen M - 1) [] =
            liftVals1 P
              (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).1
              (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.1
              (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.2.1
              (powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1)).2.2.2
              ((ys.map Ex.abs).map (hv P 1 1 1)) := by
          have := liftPows1_getD P y.abs my (maxRowLen M - 1) (by omega)
          rw [hmY, ← powsEx_abs, ← List.map_take] at this
          exact this
        have hshX_eq : maxShape (xs.map (hv P 1 1 1)) =
            powShape (hv P 1 1 1 x.abs) (M.length - 1) := by
          rw [← maxShape_hv_abs P xs]
          have : xs.map Ex.abs = powsEx x.abs (M.length - 1) := by
            rw [show xs = powsEx x (M.length - 1) by
              simpa [xs, hmX] using powsEx_take_eq x mx (M.length - 1) (by omega), powsEx_abs]
          rw [this, maxShape_pows_eq]
        have hshY_eq : maxShape (ys.map (hv P 1 1 1)) =
            powShape (hv P 1 1 1 y.abs) (maxRowLen M - 1) := by
          rw [← maxShape_hv_abs P ys]
          have : ys.map Ex.abs = powsEx y.abs (maxRowLen M - 1) := by
            rw [show ys = powsEx y (maxRowLen M - 1) by
              simpa [ys, hmY] using powsEx_take_eq y my (maxRowLen M - 1) (by omega), powsEx_abs]
          rw [this, maxShape_pows_eq]
        rw [hpx, hpy, ← hshX_eq, ← hshY_eq, dotExBil_abs]
        set shX := maxShape (xs.map (hv P 1 1 1))
        set shY := maxShape (ys.map (hv P 1 1 1))
        have hdomX :
            ShapeDom shX.1 shX.2.1 shX.2.2.1 shX.2.2.2 ((xs.map Ex.abs).map (hv P 1 1 1)) := by
          rw [show shX = maxShape ((xs.map Ex.abs).map (hv P 1 1 1)) from
            (maxShape_hv_abs P xs).symm]
          exact maxShape_dom _
        have hdomY :
            ShapeDom shY.1 shY.2.1 shY.2.2.1 shY.2.2.2 ((ys.map Ex.abs).map (hv P 1 1 1)) := by
          rw [show shY = maxShape ((ys.map Ex.abs).map (hv P 1 1 1)) from
            (maxShape_hv_abs P ys).symm]
          exact maxShape_dom _
        simp only [liftVals1_eq, dotInt_eq]
        simpa [List.map_map, Function.comp_def] using
          (hv_dotExBil P 1 1 1 shX.1 shX.2.1 shX.2.2.1 shX.2.2.2
            shY.1 shY.2.1 shY.2.2.1 shY.2.2.2 (ys.map Ex.abs) hdomY
            (M.map fun row => row.map fun c => (c.natAbs : ℤ)) (xs.map Ex.abs) hdomX).symm
      cases rest with
      | nil =>
        simp only [g3Abs1.loop, g3Ex.loop, List.map_cons, bindNat_eq, bindShape_eq,
          bindListInt_eq, bindHV_eq]
        split_ifs with hl
        · rfl
        · rw [hbil_fn hl]; rfl
      | cons M' rest' =>
        have hih := ih hs' (fun A hA => hbnd A (by simp [hA]))
        simp only [g3Abs1.loop, g3Ex.loop, List.map_cons, bindNat_eq, bindShape_eq,
          bindListInt_eq, bindHV_eq] at hih ⊢
        rw [hih]
        split_ifs with hl
        · simp [addHV1, hv, Ex.abs, bindListNat_eq, bindNat_eq, lift1_eq, exZero, hvZero]
        · rw [hbil_fn hl]
          simp [addHV1, mulHV, hv, Ex.abs, bindListNat_eq, bindNat_eq, lift1_eq]

theorem g3HVS_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : Ex) (Ms : List (List (List ℤ))) :
    let b0 : ℤ := ((2 ^ s0 : ℕ) : ℤ)
    let b1 : ℤ := ((2 ^ s1 : ℕ) : ℤ)
    let b2 : ℤ := ((2 ^ s2 : ℕ) : ℤ)
    g3HVS P i2 s0 s1 s2 (hv P b0 b1 b2 x) (hv P b0 b1 b2 y) (hv P b0 b1 b2 z) Ms =
      hv P b0 b1 b2 (g3Ex P i2 x y z Ms) := by
  intro b0 b1 b2
  unfold g3HVS g3Ex
  simp only [bindNat_eq, bindListListInt_eq, bindListHV_eq]
  rw [legListHVS_eq]
  exact g3HVS_loop_eq P s0 s1 s2 x y (maxMatRow Ms - 1) (maxMatCol Ms - 1) Ms _
    (fun M hM => ⟨by have := maxMatRow_ge_fex Ms M hM; omega,
                  by have := maxMatCol_ge_fex Ms M hM; omega⟩)

theorem g3Abs1_eq (P : List ℕ) (i2 : ℕ) (x y z : Ex) (Ms : List (List (List ℤ))) :
    g3Abs1 P i2 (hv P 1 1 1 x.abs) (hv P 1 1 1 y.abs) (hv P 1 1 1 z.abs) Ms =
      hv P 1 1 1 (g3Ex P i2 x y z Ms).abs := by
  unfold g3Abs1 g3Ex
  simp only [bindNat_eq, bindListListInt_eq, bindListHV_eq]
  rw [legListAbs1_eq]
  exact g3Abs1_loop_eq P x y (maxMatRow Ms - 1) (maxMatCol Ms - 1) Ms _
    (fun M hM => ⟨by have := maxMatRow_ge_fex Ms M hM; omega,
                  by have := maxMatCol_ge_fex Ms M hM; omega⟩)

/-! ## Structured fast expression `FEx` and `bindFEx` -/

/-- Structured polynomial expression with native univariate polynomials and `G3` kernel sums. -/
inductive FEx where
  | c (n : ℤ) (ks : List ℕ)
  | v (i : ℕ)
  | add (a b : FEx)
  | mul (a b : FEx)
  | smul (n : ℤ) (a : FEx)
  | poly (x : FEx) (cs : List ℤ)
  | g3 (x y z : FEx) (Ms : List (List (List ℤ)))

/-- Compile `FEx` to `PackedBernstein.Hom.Ex`. -/
def FEx.toEx (P : List ℕ) (i2 : ℕ) : FEx → Ex
  | .c n ks => .c n ks
  | .v i => .v i
  | .add a b => .add (a.toEx P i2) (b.toEx P i2)
  | .mul a b => .mul (a.toEx P i2) (b.toEx P i2)
  | .smul n a => .mul (.c n []) (a.toEx P i2)
  | .poly x cs =>
    let xp := powsEx (x.toEx P i2) (cs.length - 1)
    let sh := maxShape (xp.map (hv P 1 1 1))
    dotExAux cs xp (padEx sh.1 sh.2.1 sh.2.2.1 sh.2.2.2)
  | .g3 x y z Ms => g3Ex P i2 (x.toEx P i2) (y.toEx P i2) (z.toEx P i2) Ms

/-- Strict `HV` evaluation of `FEx` at `(2^s0, 2^s1, 2^s2)`. -/
def evalFExS (P : List ℕ) (i2 s0 s1 s2 : ℕ) : FEx → HV
  | .c n ks => ⟨n, ks, 0, 0, 0⟩
  | .v 0 => ⟨((p2 s0 : ℕ) : ℤ), [], 1, 0, 0⟩
  | .v 1 => ⟨((p2 s1 : ℕ) : ℤ), [], 0, 1, 0⟩
  | .v _ => ⟨((p2 s2 : ℕ) : ℤ), [], 0, 0, 1⟩
  | .add a b =>
    bindHV (evalFExS P i2 s0 s1 s2 a) fun ha =>
    bindHV (evalFExS P i2 s0 s1 s2 b) fun hb =>
      addHVS P s0 s1 s2 ha hb
  | .mul a b =>
    bindHV (evalFExS P i2 s0 s1 s2 a) fun ha =>
    bindHV (evalFExS P i2 s0 s1 s2 b) fun hb =>
      mulHV ha hb
  | .smul n a =>
    bindHV (evalFExS P i2 s0 s1 s2 a) fun ha => smulHV n ha
  | .poly x cs =>
    bindHV (evalFExS P i2 s0 s1 s2 x) fun hx =>
    bindListHV (powsHV hx (cs.length - 1)) fun xp =>
    bindShape (maxShape xp) fun ks d0 d1 d2 =>
    bindListInt (liftValsS P s0 s1 s2 ks d0 d1 d2 xp) fun vals =>
      ⟨dotInt cs vals, ks, d0, d1, d2⟩
  | .g3 x y z Ms =>
    bindHV (evalFExS P i2 s0 s1 s2 x) fun hx =>
    bindHV (evalFExS P i2 s0 s1 s2 y) fun hy =>
    bindHV (evalFExS P i2 s0 s1 s2 z) fun hz =>
      g3HVS P i2 s0 s1 s2 hx hy hz Ms

/-- Strict `HV` evaluation of `(FEx.toEx P i2 e).abs` at `(1, 1, 1)`. -/
def evalFEx1 (P : List ℕ) (i2 : ℕ) : FEx → HV
  | .c n ks => ⟨(n.natAbs : ℤ), ks, 0, 0, 0⟩
  | .v 0 => ⟨1, [], 1, 0, 0⟩
  | .v 1 => ⟨1, [], 0, 1, 0⟩
  | .v _ => ⟨1, [], 0, 0, 1⟩
  | .add a b =>
    bindHV (evalFEx1 P i2 a) fun ha =>
    bindHV (evalFEx1 P i2 b) fun hb =>
      addHV1 P ha hb
  | .mul a b =>
    bindHV (evalFEx1 P i2 a) fun ha =>
    bindHV (evalFEx1 P i2 b) fun hb =>
      mulHV ha hb
  | .smul n a =>
    bindHV (evalFEx1 P i2 a) fun ha => smulHV (n.natAbs : ℤ) ha
  | .poly x cs =>
    bindHV (evalFEx1 P i2 x) fun hx =>
    bindListHV (powsHV hx (cs.length - 1)) fun xp =>
    bindShape (maxShape xp) fun ks d0 d1 d2 =>
    bindListInt (liftVals1 P ks d0 d1 d2 xp) fun vals =>
      ⟨dotInt (cs.map fun c => (c.natAbs : ℤ)) vals, ks, d0, d1, d2⟩
  | .g3 x y z Ms =>
    bindHV (evalFEx1 P i2 x) fun hx =>
    bindHV (evalFEx1 P i2 y) fun hy =>
    bindHV (evalFEx1 P i2 z) fun hz =>
      g3Abs1 P i2 hx hy hz Ms

theorem evalFExS_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) : ∀ e : FEx,
    evalFExS P i2 s0 s1 s2 e =
      hv P ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ) (e.toEx P i2)
  | .c _ _ => rfl
  | .v 0 => by simp [evalFExS, FEx.toEx, hv, p2_eq]
  | .v 1 => by simp [evalFExS, FEx.toEx, hv, p2_eq]
  | .v (_ + 2) => by simp [evalFExS, FEx.toEx, hv, p2_eq]
  | .add a b => by
    simp only [evalFExS, FEx.toEx, bindHV_eq, evalFExS_eq P i2 s0 s1 s2 a,
      evalFExS_eq P i2 s0 s1 s2 b, addHVS, hv, bindListNat_eq, bindNat_eq, liftS_eq]
  | .mul a b => by
    simp only [evalFExS, FEx.toEx, bindHV_eq, evalFExS_eq P i2 s0 s1 s2 a,
      evalFExS_eq P i2 s0 s1 s2 b, mulHV, hv]
  | .smul n a => by
    simp only [evalFExS, FEx.toEx, bindHV_eq, evalFExS_eq P i2 s0 s1 s2 a, smulHV, hv, zadd,
      Nat.zero_add]
  | .poly x cs => by
    set b0 : ℤ := ((2 ^ s0 : ℕ) : ℤ)
    set b1 : ℤ := ((2 ^ s1 : ℕ) : ℤ)
    set b2 : ℤ := ((2 ^ s2 : ℕ) : ℤ)
    simp only [evalFExS, FEx.toEx, bindHV_eq, bindListHV_eq, bindShape_eq, bindListInt_eq,
      evalFExS_eq P i2 s0 s1 s2 x, powsHV_eq]
    set xp := powsEx (x.toEx P i2) (cs.length - 1)
    have hsh : maxShape (xp.map (hv P b0 b1 b2)) = maxShape (xp.map (hv P 1 1 1)) :=
      maxShape_hv_eq P b0 b1 b2 1 1 1 xp
    rw [hsh]
    set sh := maxShape (xp.map (hv P 1 1 1))
    have hdom : ShapeDom sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 (xp.map (hv P b0 b1 b2)) := by
      rw [← hsh]; exact maxShape_dom _
    rw [liftValsS_eq, List.map_map, dotInt_eq]
    exact (hv_dotExAux P b0 b1 b2 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 cs xp hdom).symm
  | .g3 x y z Ms => by
    simp only [evalFExS, FEx.toEx, bindHV_eq, evalFExS_eq P i2 s0 s1 s2 x,
      evalFExS_eq P i2 s0 s1 s2 y, evalFExS_eq P i2 s0 s1 s2 z]
    exact g3HVS_eq P i2 s0 s1 s2 _ _ _ Ms

theorem evalFEx1_eq (P : List ℕ) (i2 : ℕ) : ∀ e : FEx,
    evalFEx1 P i2 e = hv P 1 1 1 (e.toEx P i2).abs
  | .c _ _ => rfl
  | .v 0 => rfl
  | .v 1 => rfl
  | .v (_ + 2) => rfl
  | .add a b => by
    simp only [evalFEx1, FEx.toEx, Ex.abs, bindHV_eq, evalFEx1_eq P i2 a, evalFEx1_eq P i2 b,
      addHV1, hv, bindListNat_eq, bindNat_eq, lift1_eq]
  | .mul a b => by
    simp only [evalFEx1, FEx.toEx, Ex.abs, bindHV_eq, evalFEx1_eq P i2 a, evalFEx1_eq P i2 b,
      mulHV, hv]
  | .smul n a => by
    simp only [evalFEx1, FEx.toEx, Ex.abs, bindHV_eq, evalFEx1_eq P i2 a, smulHV, hv, zadd,
      Nat.zero_add]
  | .poly x cs => by
    simp only [evalFEx1, FEx.toEx, bindHV_eq, bindListHV_eq, bindShape_eq, bindListInt_eq,
      evalFEx1_eq P i2 x, powsHV_eq, ← powsEx_abs]
    set xp := powsEx (x.toEx P i2) (cs.length - 1)
    have hsh : maxShape ((xp.map Ex.abs).map (hv P 1 1 1)) = maxShape (xp.map (hv P 1 1 1)) :=
      maxShape_hv_abs P xp
    rw [hsh]
    set sh := maxShape (xp.map (hv P 1 1 1))
    have hdom : ShapeDom sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 ((xp.map Ex.abs).map (hv P 1 1 1)) := by
      rw [← hsh]; exact maxShape_dom _
    rw [liftVals1_eq, List.map_map, dotInt_eq, dotExAux_abs]
    exact (hv_dotExAux P 1 1 1 sh.1 sh.2.1 sh.2.2.1 sh.2.2.2
      (cs.map fun c => (c.natAbs : ℤ)) (xp.map Ex.abs) hdom).symm
  | .g3 x y z Ms => by
    simp only [evalFEx1, FEx.toEx, bindHV_eq, evalFEx1_eq P i2 x, evalFEx1_eq P i2 y,
      evalFEx1_eq P i2 z]
    exact g3Abs1_eq P i2 _ _ _ Ms

/-! ## Division-free `repFast`, `digsFast`, `okBFast`, `bindUpFast`, and `bindFEx` -/

/-- Structural fuel-bounded doubling for `∑_{i < n} 2 ^ (i * w)` (zero division, zero WF). -/
def repFastGo (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, n =>
    if n == 0 then 0
    else if n == 1 then 1
    else
      bindNat (n / 2) fun h =>
      bindNat (repFastGo w d h) fun r =>
      bindNat (r + (r <<< (w * h))) fun r2 =>
        if n % 2 == 0 then r2 else 1 + (r2 <<< w)

/-- Division-free `rep n w` (structural doubling for `n < 2 ^ 32`, fallback `repS`). -/
def repFast (n w : ℕ) : ℕ :=
  if w == 0 then 0
  else if Nat.blt n (1 <<< 32) then repFastGo w 32 n
  else repS n w

private theorem repFastGo_mul (w : ℕ) : ∀ d n, n < 2 ^ d →
    repFastGo w d n * (2 ^ w - 1) = 2 ^ (w * n) - 1
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; simp [repFastGo]
  | d + 1, n, hn => by
    unfold repFastGo
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp
      · have hlt : n / 2 < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have ih := repFastGo_mul w d (n / 2) hlt
        simp only [beq_iff_eq, h0, h1, ↓reduceIte, bindNat_eq, Nat.shiftLeft_eq]
        set h := n / 2
        have hp1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hph : 1 ≤ 2 ^ (w * h) := Nat.one_le_two_pow
        have hr2 : (repFastGo w d h + repFastGo w d h * 2 ^ (w * h)) * (2 ^ w - 1) =
            2 ^ (w * (2 * h)) - 1 := by
          have hfac : (repFastGo w d h + repFastGo w d h * 2 ^ (w * h)) * (2 ^ w - 1) =
              (repFastGo w d h * (2 ^ w - 1)) * (1 + 2 ^ (w * h)) := by ring
          rw [hfac, ih]
          zify [hph, Nat.one_le_two_pow (n := w * (2 * h))]
          have : (2 : ℤ) ^ (w * (2 * h)) = ((2 : ℤ) ^ (w * h)) ^ 2 := by
            rw [← pow_mul]; congr 1; ring
          rw [this]; ring
        split_ifs with he
        · have hn2 : 2 * h = n := by omega
          rwa [hn2] at hr2
        · have hn2 : 2 * h + 1 = n := by omega
          have hfac : (1 + (repFastGo w d h + repFastGo w d h * 2 ^ (w * h)) * 2 ^ w) *
                (2 ^ w - 1) =
              (2 ^ w - 1) +
                ((repFastGo w d h + repFastGo w d h * 2 ^ (w * h)) * (2 ^ w - 1)) * 2 ^ w := by
            ring
          rw [hfac, hr2]
          zify [hp1, Nat.one_le_two_pow (n := w * (2 * h)), Nat.one_le_two_pow (n := w * n)]
          have : (2 : ℤ) ^ (w * n) = (2 : ℤ) ^ (w * (2 * h)) * (2 : ℤ) ^ w := by
            rw [← pow_add]; congr 1; rw [← hn2]; ring
          rw [this]; ring

theorem repFast_eq (n w : ℕ) : repFast n w = rep n w := by
  unfold repFast
  split_ifs with hw hlt
  · rw [beq_iff_eq] at hw; subst hw; simp [rep]
  · rw [beq_iff_eq] at hw
    rw [Nat.blt_eq, Nat.shiftLeft_eq, one_mul] at hlt
    have hpos : 0 < 2 ^ w - 1 := by
      have : 1 < 2 ^ w := Nat.one_lt_two_pow hw
      omega
    rw [rep, ← repFastGo_mul w 32 n hlt, Nat.mul_div_cancel _ hpos]
  · exact repS_eq n w

private theorem shr32_add_lt {q id : ℕ} (hid : id < 2 ^ 32) :
    ((q <<< 32) + id) >>> 32 = q := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpos : 0 < 2 ^ 32 := Nat.two_pow_pos 32
  rw [Nat.mul_comm q (2 ^ 32), Nat.mul_add_div hpos, Nat.div_eq_of_lt hid, Nat.add_zero]

private theorem shr_add32_lt {q s id : ℕ} (hid : id < 2 ^ 32) :
    ((q <<< 32) + id) >>> (s + 32) = q >>> s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add,
    Nat.mul_comm (2 ^ s) (2 ^ 32), ← Nat.div_div_eq_div_mul]
  have h := shr32_add_lt (q := q) hid
  rw [Nat.shiftRight_eq_div_pow] at h
  rw [h]

private theorem sub_shl_eq_mod (q s : ℕ) : q - (q >>> s) <<< s = q % 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdm := Nat.div_add_mod q (2 ^ s)
  have hmul : 2 ^ s * (q / 2 ^ s) = q / 2 ^ s * 2 ^ s := Nat.mul_comm _ _
  omega

private theorem digs_mod_eq (F d n q : ℕ) : digs F d n (q % 2 ^ (F * n)) = digs F d n q := by
  rw [digs_eq, digs_eq]
  refine List.map_congr_left fun i hi => ?_
  have hin : i < n := List.mem_range.mp hi
  have hle : F * i + F ≤ F * n := by
    have : F * (i + 1) ≤ F * n := Nat.mul_le_mul_left F hin
    rw [Nat.mul_succ] at this; exact this
  unfold dig
  have hpow : 2 ^ (F * n) = 2 ^ (F * i) * 2 ^ F * 2 ^ (F * n - (F * i + F)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpow, show 2 ^ (F * i) * 2 ^ F * 2 ^ (F * n - (F * i + F)) =
      2 ^ (F * n - (F * i + F)) * 2 ^ F * 2 ^ (F * i) by ring,
    Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]

/-- Salted shift-and-subtract digit extraction avoiding 32-bit `mpz::hash` collisions in the
kernel `whnf` cache. -/
def digsSaltedGo (F : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, Qs, _, acc => (List.range n).map (dig F (Qs >>> 32)) ++ acc
  | d + 1, n, Qs, id, acc =>
    match n with
    | 0 => acc
    | 1 => bindNat (Qs >>> 32) fun v => v :: acc
    | _ =>
      bindNat (n / 2) fun m =>
      bindNat (F * m) fun s =>
      bindNat (2 * id) fun idL =>
      bindNat (idL + 1) fun idR =>
      bindNat (((Qs >>> (s + 32)) <<< 32) + idR) fun hiS =>
      bindNat ((Qs - ((hiS >>> 32) <<< (s + 32))) + id) fun loS =>
        digsSaltedGo F d m loS idL (digsSaltedGo F d (n - m) hiS idR acc)

/-- Salted shift-and-subtract digit extraction keeping each leaf salted with a unique low-32 tag. -/
def digsSaltedLeafGo (F : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, Qs, _, acc =>
      (List.range n).map (fun i => ((dig F (Qs >>> 32) i) <<< 32) + 1) ++ acc
  | d + 1, n, Qs, id, acc =>
    match n with
    | 0 => acc
    | 1 => Qs :: acc
    | _ =>
      bindNat (n / 2) fun m =>
      bindNat (F * m) fun s =>
      bindNat (2 * id) fun idL =>
      bindNat (idL + 1) fun idR =>
      bindNat (((Qs >>> (s + 32)) <<< 32) + idR) fun hiS =>
      bindNat ((Qs - ((hiS >>> 32) <<< (s + 32))) + id) fun loS =>
        digsSaltedLeafGo F d m loS idL (digsSaltedLeafGo F d (n - m) hiS idR acc)

/-- Shift-and-subtract digit extraction matching `digs`, salted to avoid kernel cache collisions. -/
def digsFast (F d n Q : ℕ) : List ℕ :=
  bindNat Q fun q =>
  if Nat.ble d 30 then
    bindNat (F * n) fun fn =>
    bindNat (q - ((q >>> fn) <<< fn)) fun Qtrim =>
    bindNat ((Qtrim <<< 32) + 1) fun Qs =>
      digsSaltedGo F d n Qs 1 []
  else
    digs F d n q

/-- Salted-leaf digit extraction whose `(· >>> 32)` projection matches `digs`. -/
def digsFastSalted (F d n Q : ℕ) : List ℕ :=
  bindNat Q fun q =>
  if Nat.ble d 30 then
    bindNat (F * n) fun fn =>
    bindNat (q - ((q >>> fn) <<< fn)) fun Qtrim =>
    bindNat ((Qtrim <<< 32) + 1) fun Qs =>
      digsSaltedLeafGo F d n Qs 1 []
  else
    (digs F d n q).map fun v => (v <<< 32) + 1

private theorem digsSaltedGo_eq (F : ℕ) : ∀ (d n Q id : ℕ) (acc : List ℕ),
    (id + 1) * 2 ^ d ≤ 2 ^ 32 → Q < 2 ^ (F * n) →
    digsSaltedGo F d n ((Q <<< 32) + id) id acc = digs F d n Q ++ acc
  | 0, n, Q, id, acc, hid, _ => by
    have hlt : id < 2 ^ 32 := by simp at hid; omega
    simp only [digsSaltedGo, shr32_add_lt hlt, digs]
  | d + 1, n, Q, id, acc, hid, hQ => by
    have hlt : id < 2 ^ 32 := by
      have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      nlinarith
    match n with
    | 0 => simp [digsSaltedGo, digs]
    | 1 =>
      have hQf : Q < 2 ^ F := by simpa using hQ
      simp only [digsSaltedGo, bindNat_eq, shr32_add_lt hlt, digs, le_refl, ↓reduceIte,
        List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append, dig,
        mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hQf]
    | n + 2 =>
      set m := (n + 2) / 2
      set s := F * m
      set idL := 2 * id
      set idR := idL + 1
      have hmul : (id + 1) * 2 ^ (d + 1) = (idR + 1) * 2 ^ d := by
        simp only [idR, idL, pow_succ]; ring
      have hidR_inv : (idR + 1) * 2 ^ d ≤ 2 ^ 32 := hmul ▸ hid
      have hidL_inv : (idL + 1) * 2 ^ d ≤ 2 ^ 32 := by
        have : idL + 1 ≤ idR + 1 := by omega
        exact (Nat.mul_le_mul_right _ this).trans hidR_inv
      have hidR_lt : idR < 2 ^ 32 := by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        nlinarith
      have hhi : (((Q <<< 32) + id) >>> (s + 32)) = Q >>> s := shr_add32_lt hlt
      have hlo_val : ((Q <<< 32) + id) - ((Q >>> s) <<< (s + 32)) + id =
          ((Q % 2 ^ s) <<< 32) + idL := by
        have hdm := Nat.div_add_mod Q (2 ^ s)
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, pow_add]
        have h1 : Q * 2 ^ 32 = (Q % 2 ^ s) * 2 ^ 32 + Q / 2 ^ s * (2 ^ s * 2 ^ 32) := by
          calc Q * 2 ^ 32 = (2 ^ s * (Q / 2 ^ s) + Q % 2 ^ s) * 2 ^ 32 := by rw [hdm]
            _ = (Q % 2 ^ s) * 2 ^ 32 + Q / 2 ^ s * (2 ^ s * 2 ^ 32) := by ring
        rw [h1]
        simp only [idL]; omega
      have hQlo : Q % 2 ^ s < 2 ^ (F * m) := Nat.mod_lt Q (Nat.two_pow_pos _)
      have hQhi : Q >>> s < 2 ^ (F * (n + 2 - m)) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (F * (n + 2)) = 2 ^ s * 2 ^ (F * (n + 2 - m)) := by
          rw [← pow_add, ← Nat.mul_add]
          congr 2; omega
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← hpow]
        exact hQ
      have hgt : ¬ (n + 2) ≤ 1 := by omega
      have hstep : digsSaltedGo F (d + 1) (n + 2) ((Q <<< 32) + id) id acc =
          digsSaltedGo F d m
            (((Q <<< 32) + id) -
              ((((((Q <<< 32) + id) >>> (s + 32)) <<< 32) + idR) >>> 32 <<< (s + 32)) + id)
            idL
            (digsSaltedGo F d (n + 2 - m)
              ((((Q <<< 32) + id) >>> (s + 32)) <<< 32 + idR) idR acc) := by
        simp only [digsSaltedGo, bindNat_eq, m, s, idL, idR]
      rw [hstep, hhi, shr32_add_lt hidR_lt, hlo_val,
        digsSaltedGo_eq F d (n + 2 - m) (Q >>> s) idR acc hidR_inv hQhi,
        digsSaltedGo_eq F d m (Q % 2 ^ s) idL _ hidL_inv hQlo]
      simp only [digs, hgt, ↓reduceIte, m, s, Nat.shiftRight_eq_div_pow, List.append_assoc]

private theorem digsSaltedLeafGo_eq (F : ℕ) : ∀ (d n Q id : ℕ) (acc : List ℕ),
    (id + 1) * 2 ^ d ≤ 2 ^ 32 → Q < 2 ^ (F * n) →
    (digsSaltedLeafGo F d n ((Q <<< 32) + id) id acc).map (· >>> 32) =
      digs F d n Q ++ acc.map (· >>> 32)
  | 0, n, Q, id, acc, hid, _ => by
    have hlt : id < 2 ^ 32 := by simp at hid; omega
    have h1 : (1 : ℕ) < 2 ^ 32 := by norm_num
    simp only [digsSaltedLeafGo, List.map_append, List.map_map, Function.comp_def,
      shr32_add_lt hlt, shr32_add_lt h1, digs]
  | d + 1, n, Q, id, acc, hid, hQ => by
    have hlt : id < 2 ^ 32 := by
      have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      nlinarith
    match n with
    | 0 => simp [digsSaltedLeafGo, digs]
    | 1 =>
      have hQf : Q < 2 ^ F := by simpa using hQ
      simp only [digsSaltedLeafGo, List.map_cons, shr32_add_lt hlt, digs, le_refl, ↓reduceIte,
        List.range_one, List.map_nil, List.cons_append, List.nil_append, dig, mul_zero,
        pow_zero, Nat.div_one, Nat.mod_eq_of_lt hQf]
    | n + 2 =>
      set m := (n + 2) / 2
      set s := F * m
      set idL := 2 * id
      set idR := idL + 1
      have hmul : (id + 1) * 2 ^ (d + 1) = (idR + 1) * 2 ^ d := by
        simp only [idR, idL, pow_succ]; ring
      have hidR_inv : (idR + 1) * 2 ^ d ≤ 2 ^ 32 := hmul ▸ hid
      have hidL_inv : (idL + 1) * 2 ^ d ≤ 2 ^ 32 := by
        have : idL + 1 ≤ idR + 1 := by omega
        exact (Nat.mul_le_mul_right _ this).trans hidR_inv
      have hidR_lt : idR < 2 ^ 32 := by
        have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        nlinarith
      have hhi : (((Q <<< 32) + id) >>> (s + 32)) = Q >>> s := shr_add32_lt hlt
      have hlo_val : ((Q <<< 32) + id) - ((Q >>> s) <<< (s + 32)) + id =
          ((Q % 2 ^ s) <<< 32) + idL := by
        have hdm := Nat.div_add_mod Q (2 ^ s)
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, pow_add]
        have h1 : Q * 2 ^ 32 = (Q % 2 ^ s) * 2 ^ 32 + Q / 2 ^ s * (2 ^ s * 2 ^ 32) := by
          calc Q * 2 ^ 32 = (2 ^ s * (Q / 2 ^ s) + Q % 2 ^ s) * 2 ^ 32 := by rw [hdm]
            _ = (Q % 2 ^ s) * 2 ^ 32 + Q / 2 ^ s * (2 ^ s * 2 ^ 32) := by ring
        rw [h1]
        simp only [idL]; omega
      have hQlo : Q % 2 ^ s < 2 ^ (F * m) := Nat.mod_lt Q (Nat.two_pow_pos _)
      have hQhi : Q >>> s < 2 ^ (F * (n + 2 - m)) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (F * (n + 2)) = 2 ^ s * 2 ^ (F * (n + 2 - m)) := by
          rw [← pow_add, ← Nat.mul_add]
          congr 2; omega
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← hpow]
        exact hQ
      have hgt : ¬ (n + 2) ≤ 1 := by omega
      have hstep : digsSaltedLeafGo F (d + 1) (n + 2) ((Q <<< 32) + id) id acc =
          digsSaltedLeafGo F d m
            (((Q <<< 32) + id) -
              ((((((Q <<< 32) + id) >>> (s + 32)) <<< 32) + idR) >>> 32 <<< (s + 32)) + id)
            idL
            (digsSaltedLeafGo F d (n + 2 - m)
              ((((Q <<< 32) + id) >>> (s + 32)) <<< 32 + idR) idR acc) := by
        simp only [digsSaltedLeafGo, bindNat_eq, m, s, idL, idR]
      rw [hstep, hhi, shr32_add_lt hidR_lt, hlo_val,
        digsSaltedLeafGo_eq F d m (Q % 2 ^ s) idL _ hidL_inv hQlo,
        digsSaltedLeafGo_eq F d (n + 2 - m) (Q >>> s) idR acc hidR_inv hQhi]
      simp only [digs, hgt, ↓reduceIte, m, s, Nat.shiftRight_eq_div_pow, List.append_assoc]

theorem digsFast_eq (F d n Q : ℕ) : digsFast F d n Q = digs F d n Q := by
  unfold digsFast
  rw [bindNat_eq]
  split_ifs with hd
  · rw [Nat.ble_eq] at hd
    have hinv : (1 + 1) * 2 ^ d ≤ 2 ^ 32 := by
      have h1 : 2 ^ d ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hd
      norm_num at h1 ⊢; omega
    simp only [bindNat_eq, sub_shl_eq_mod]
    rw [digsSaltedGo_eq F d n _ 1 [] hinv (Nat.mod_lt Q (Nat.two_pow_pos _)),
      List.append_nil, digs_mod_eq]
  · rfl

theorem digsFastSalted_eq (F d n Q : ℕ) :
    (digsFastSalted F d n Q).map (· >>> 32) = digs F d n Q := by
  unfold digsFastSalted
  rw [bindNat_eq]
  split_ifs with hd
  · rw [Nat.ble_eq] at hd
    have hinv : (1 + 1) * 2 ^ d ≤ 2 ^ 32 := by
      have h1 : 2 ^ d ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hd
      norm_num at h1 ⊢; omega
    simp only [bindNat_eq, sub_shl_eq_mod]
    rw [digsSaltedLeafGo_eq F d n _ 1 [] hinv (Nat.mod_lt Q (Nat.two_pow_pos _)),
      List.map_nil, List.append_nil, digs_mod_eq]
  · have h1 : (1 : ℕ) < 2 ^ 32 := by norm_num
    simp only [List.map_map, Function.comp_def, shr32_add_lt h1, List.map_id']

/-- Direct three-list check matching `(((ds.zip xs).zip fs).all ...)` with zero `Prod` pairs. -/
def checkDigs (kp fm1 cOkp : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | d :: ds, xv :: xs, f :: fs =>
    Nat.ble ((xv <<< kp) + (f <<< fm1)) (f * d + cOkp) && checkDigs kp fm1 cOkp ds xs fs
  | _, _, _ => true

/-- Salted-leaf variant of `checkDigs` decoding `(d1 >>> 32)` at each leaf. -/
def checkDigsS (kp fm1 cOkp : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | d1 :: ds, xv :: xs, f :: fs =>
    Nat.ble ((xv <<< kp) + (f <<< fm1)) (f * (d1 >>> 32) + cOkp) &&
      checkDigsS kp fm1 cOkp ds xs fs
  | _, _, _ => true

private theorem checkDigs_eq (kp fm1 cOkp : ℕ) : ∀ (ds xs fs : List ℕ),
    checkDigs kp fm1 cOkp ds xs fs =
      (((ds.zip xs).zip fs).all fun p =>
        Nat.ble (p.1.2 * 2 ^ kp + p.2 * 2 ^ fm1) (p.2 * p.1.1 + cOkp))
  | d :: ds, xv :: xs, f :: fs => by
    simp only [checkDigs, List.zip_cons_cons, List.all_cons, Nat.shiftLeft_eq,
      checkDigs_eq kp fm1 cOkp ds xs fs]
  | [], _, _ => by simp [checkDigs]
  | _ :: _, [], _ => by simp [checkDigs]
  | _ :: _, _ :: _, [] => by simp [checkDigs]

private theorem checkDigsS_eq (kp fm1 cOkp : ℕ) : ∀ (ds xs fs : List ℕ),
    checkDigsS kp fm1 cOkp ds xs fs = checkDigs kp fm1 cOkp (ds.map (· >>> 32)) xs fs
  | d1 :: ds, xv :: xs, f :: fs => by
    simp only [checkDigsS, List.map_cons, checkDigs, checkDigsS_eq kp fm1 cOkp ds xs fs]
  | [], _, _ => by simp [checkDigsS, checkDigs]
  | _ :: _, [], _ => by simp [checkDigsS, checkDigs]
  | _ :: _, _ :: _, [] => by simp [checkDigsS, checkDigs]

/-- Direct two-list check for `bindUpFast` with zero `Prod` pairs. -/
def checkUpDigs (k cOk off : ℕ) : List ℕ → List ℕ → Bool
  | d :: ds, yv :: ys =>
    Nat.ble (d + cOk) ((yv <<< k) + off) && checkUpDigs k cOk off ds ys
  | _, _ => true

private theorem checkUpDigs_eq (k cOk off : ℕ) : ∀ (ds ys : List ℕ),
    checkUpDigs k cOk off ds ys =
      ((ds.zip ys).all fun p => Nat.ble (p.1 + cOk) ((p.2 <<< k) + off))
  | d :: ds, yv :: ys => by
    simp only [checkUpDigs, List.zip_cons_cons, List.all_cons, checkUpDigs_eq k cOk off ds ys]
  | [], _ => by simp [checkUpDigs]
  | _ :: _, [] => by simp [checkUpDigs]

/-- CPS divide-and-conquer big-endian chunk decoder (zero `take`/`drop`). -/
def ofChunksGo {α : Type*} (bits : ℕ) :
    ℕ → ℕ → List ℕ → (ℕ → List ℕ → α) → α
  | _, 0, l, k => k 0 l
  | _, 1, c :: l, k => k c l
  | _, 1, [], k => k 0 []
  | 0, _, l, k => k (l.foldl (fun acc c => (acc <<< bits) + c) 0) []
  | d + 1, n, l, k =>
    bindNat (n / 2) fun m =>
    bindNat (n - m) fun r =>
    ofChunksGo bits d m l fun hi l1 =>
    ofChunksGo bits d r l1 fun lo l2 =>
      k ((hi <<< (bits * r)) + lo) l2

/-- Decode a big-endian list of 256-bit chunks in `O(K log K)` bitshifts. -/
def ofChunksTree (l : List ℕ) : ℕ :=
  bindNat l.length fun n => ofChunksGo 256 16 n l fun v _ => v

/-- Decode a big-endian list of 320-bit chunks in `O(K log K)` bitshifts. -/
def ofChunksTree320 (l : List ℕ) : ℕ :=
  bindNat l.length fun n => ofChunksGo 320 16 n l fun v _ => v

/-- `O(N log N)` bitshift-only `Cfg.okB` check (zero division). -/
def okBFast (c : Cfg) (x : ℕ) : Bool :=
  bindNat x fun x' =>
  bindNat c.N fun N =>
  bindNat (c.W * N) fun wn =>
  bindNat (1 <<< (c.B + 1)) fun lim =>
    ((x' >>> wn) == 0) && (digsFast c.W 16 N x').all fun v => Nat.ble v lim

theorem okB_of_Fast {c : Cfg} {x : ℕ} (h : okBFast c x = true) :
    c.okB x = true := by
  simp only [okBFast, bindNat_eq, Bool.and_eq_true, beq_iff_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, one_mul, digsFast_eq, digs_eq c.W 16 c.N x, List.all_eq_true,
    List.mem_map, List.mem_range, Nat.ble_eq] at h
  obtain ⟨hdiv, hall⟩ := h
  have hlt : x < 2 ^ (c.W * c.N) := by
    by_contra hge
    have hpos : 0 < x / 2 ^ (c.W * c.N) := Nat.div_pos (by omega) (Nat.two_pow_pos _)
    omega
  simp only [Cfg.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hlt, fun i hi => ?_⟩
  have hle := hall (dig c.W x i) ⟨i, hi, rfl⟩
  simpa [fld, dig] using hle

/-- Shift-based Horner evaluation in base `2 ^ s` over `ℤ`. -/
def hzS (s : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: L => bindInt (hzS s L) fun r => a + intShl r s

theorem hzS_eq (s : ℕ) : ∀ L : List ℤ, hzS s L = hz ((2 ^ s : ℕ) : ℤ) L
  | [] => rfl
  | a :: L => by
    simp only [hzS, hz, bindInt_eq, hzS_eq s L, intShl_eq]
    ring

/-- Strict sum of `B` terms for `packedUpFast`. -/
def packedUpSum (s0 s1 s2 : ℕ) : ℤ → List Term → ℤ
  | acc, [] => acc
  | acc, t :: rest =>
    bindInt (hzS s0 t.2.1) fun v0 =>
    bindInt (hzS s1 t.2.2.1) fun v1 =>
    bindInt (hzS s2 t.2.2.2) fun v2 =>
    bindInt (acc + t.1 * v0 * v1 * v2) fun acc' =>
      packedUpSum s0 s1 s2 acc' rest

private theorem packedUpSum_eq (s0 s1 s2 : ℕ) : ∀ (acc : ℤ) (B : List Term),
    packedUpSum s0 s1 s2 acc B =
      acc + (B.map fun t => t.1 * hz ((2 ^ s0 : ℕ) : ℤ) t.2.1 *
        hz ((2 ^ s1 : ℕ) : ℤ) t.2.2.1 * hz ((2 ^ s2 : ℕ) : ℤ) t.2.2.2).sum
  | acc, [] => by simp [packedUpSum]
  | acc, t :: rest => by
    simp only [packedUpSum, bindInt_eq, hzS_eq, packedUpSum_eq s0 s1 s2, List.map_cons,
      List.sum_cons]
    ring

/-- Division-free, shift-only `packedUpS`. -/
def packedUpFast (c : Cfg) (F : ℕ) (B : List Term) : ℤ :=
  bindNat F fun s2 =>
  bindNat (F * c.n2) fun s1 =>
  bindNat (F * (c.n1 * c.n2)) fun s0 =>
  bindInt (packedUpSum s0 s1 s2 0 B) fun sumB =>
  bindInt (intShl (repFast c.N F : ℤ) (F - 1)) fun off =>
    sumB + off

theorem packedUpFast_eq (c : Cfg) (F : ℕ) (B : List Term) :
    packedUpFast c F B = packedUpS c F B := by
  simp only [packedUpFast, packedUpS, bindNat_eq, bindInt_eq, packedUpSum_eq, zero_add,
    intShl_eq, repFast_eq, repS_eq, p2_eq]
  ring

/-- Division-free `O(N log N)` Gram upper binding, implying `bindUp`. -/
def bindUpFast (c : Cfg) (y k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((p2 (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    bindNat y fun y' =>
    bindNat c.N fun N =>
    bindNat (packedUpFast c F B).toNat fun Q =>
    bindNat (c.O <<< k) fun cOk =>
    bindNat (p2 (F - 1)) fun off =>
      checkUpDigs k cOk off (digsFast F 16 N Q) (digsFast c.W 16 N y')

theorem bindUp_of_Fast {c : Cfg} {y k F : ℕ} {B : List Term}
    (h : bindUpFast c y k F B = true) : bindUp c y k F B = true := by
  apply bindUp_of_S
  simpa only [bindUpFast, bindUpS, bindNat_eq, packedUpFast_eq, checkUpDigs_eq, digsFast_eq,
    digsS_eq] using h

/-- Kernel-strict version of `PackedBernstein.Hom.fac3` forcing factor lists and `a * b`. -/
def fac3Fast (n0 n1 n2 : ℕ) : List ℕ :=
  bindListNat (facs n0) fun f0 =>
  bindListNat (facs n1) fun f1 =>
  bindListNat (facs n2) fun f2 =>
    f0.flatMap fun a => f1.flatMap fun b =>
      bindNat (a * b) fun ab => f2.map fun c => ab * c

theorem fac3Fast_eq (n0 n1 n2 : ℕ) : fac3Fast n0 n1 n2 = fac3 n0 n1 n2 := by
  simp only [fac3Fast, fac3, bindListNat_eq, bindNat_eq]

/-- **Fast Kronecker binding for `FEx`.** Equal to `bindH` on `e.toEx P i2` (`bindFEx_eq`). -/
def bindFEx (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ) (F kp x : ℕ) : Bool :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat (F - 1) fun fm1 =>
  bindNat c.N fun N =>
  bindHV (evalFEx1 P i2 e) fun A =>
    decide (0 < F) && zle A.ks ks && Nat.ble A.d0 d0 && Nat.ble A.d1 d1 &&
      Nat.ble A.d2 d2 &&
      decide (lift1 P A ks d0 d1 d2 < ((p2 fm1 : ℕ) : ℤ)) &&
      (bindNat F fun s2 =>
       bindNat (F * c.n2) fun s1 =>
       bindNat (F * (c.n1 * c.n2)) fun s0 =>
       bindHV (evalFExS P i2 s0 s1 s2 e) fun R =>
       bindInt (liftS P s0 s1 s2 R ks d0 d1 d2) fun V =>
       bindNat (V + intShl (repFast N F : ℤ) fm1).toNat fun Q =>
       bindNat x fun x' =>
       bindNat (c.O <<< kp) fun cOkp =>
         checkDigsS kp fm1 cOkp (digsFastSalted F 16 N Q) (digsFast c.W 16 N x')
           (fac3Fast d0 d1 d2))

theorem bindFEx_eq (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ) (F kp x : ℕ) :
    bindFEx c P i2 e ks F kp x = bindH c P (e.toEx P i2) ks F kp x := by
  have hshl : ∀ (a b : ℕ), intShl (a : ℤ) b = ((2 ^ b : ℕ) : ℤ) * (a : ℤ) := fun a b => by
    rw [intShl_eq, mul_comm]
  simp only [bindFEx, bindH, bindHV_eq, bindInt_eq, bindNat_eq, evalFEx1_eq, evalFExS_eq,
    lift1_eq, liftS_eq, p2_eq, hshl, repFast_eq, checkDigsS_eq, digsFastSalted_eq, digsFast_eq,
    checkDigs_eq, fac3Fast_eq, Nat.shiftLeft_eq]

theorem bindH_of_FEx {c : Cfg} {P : List ℕ} {i2 : ℕ} {e : FEx} {ks : List ℕ} {F kp x : ℕ}
    (h : bindFEx c P i2 e ks F kp x = true) : bindH c P (e.toEx P i2) ks F kp x = true :=
  (bindFEx_eq c P i2 e ks F kp x) ▸ h

/-- **Single-`FEx` soundness wrapper** directly from `bindFEx`, `bindUpFast`, `okBFast`, and
`check`. -/
theorem sound_FEx {c : Cfg} (hc : c.Good) {P : List ℕ} (hP : ∀ p ∈ P, 0 < p)
    {i2 : ℕ} {e : FEx} {ks : List ℕ} {F kp x y kg FG : ℕ}
    (hb : bindFEx c P i2 e ks F kp x = true)
    (hx : okBFast c x = true) (hy : okBFast c y = true) {G : List Term}
    (hG : Terms.fits c G = true) (hbG : bindUpFast c y kg FG (Terms.conv c G) = true)
    (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ (e.toEx P i2).ev P z := by
  have hsum : sumOK c c x [x] = true := by
    simp only [sumOK, List.all_eq_true, List.mem_range, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, decide_eq_true_eq]
    intro _ _; exact le_rfl
  have key := sound_pieces hc rfl rfl rfl hP [(e.toEx P i2, F, x)]
    (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact bindH_of_FEx hb)
    hsum (okB_of_Fast hx) (okB_of_Fast hy) hG (bindUp_of_Fast hbG) t hchk z hz hz0
  simpa using key

/-- **Multi-piece `FEx` soundness wrapper** directly from per-piece `bindFEx`, `sumOK`,
`okBFast`, `bindUpFast`, and `check`. -/
theorem sound_FEx_pieces {c c' : Cfg} (hc : c.Good)
    (h0 : c'.n0 = c.n0) (h1 : c'.n1 = c.n1) (h2 : c'.n2 = c.n2)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} {ks : List ℕ} {kp x y kg FG : ℕ}
    (ps : List (FEx × ℕ × ℕ))
    (hp : ∀ q ∈ ps, bindFEx c' P i2 q.1 ks q.2.1 kp q.2.2 = true)
    (hsum : sumOK c c' x (ps.map fun q => q.2.2) = true)
    (hx : okBFast c x = true) (hy : okBFast c y = true) {G : List Term}
    (hG : Terms.fits c G = true) (hbG : bindUpFast c y kg FG (Terms.conv c G) = true)
    (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
  have key := sound_pieces hc h0 h1 h2 hP (ps.map fun q => (q.1.toEx P i2, q.2.1, q.2.2))
    (fun q hq => by
      simp only [List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      exact bindH_of_FEx (hp r hr))
    (by simpa [List.map_map, Function.comp_def] using hsum)
    (okB_of_Fast hx) (okB_of_Fast hy) hG (bindUp_of_Fast hbG) t hchk z hz hz0
  simpa [List.map_map, Function.comp_def] using key

end D4Packing.CasePairs.T2a.W19.FastFEx
