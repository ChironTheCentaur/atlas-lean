/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExPieces

/-!
# Computed coefficient nets for the box checks

The checks `bindFExScaled`, `elevSumOK` and `bindUpFast` compare a packed net with exact data. These
functions compute the best net each check accepts, so a chart need not store it:
- `netX`: the largest net below a piece (`bindFExScaled`);
- `netSum`: the largest net below the elevated sum of the pieces (`elevSumOK`);
- `netUp`: the smallest net above the Gram polynomial (`bindUpFast`).

Nothing is proved about them, and nothing needs to be: the checks run on the computed net as they
would on a stored one.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FastNet

open PackedBernstein PackedBernstein.Hom
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces

/-- Pack little-endian fields of width `w`. -/
def packLE (w n : ℕ) (rev : List ℕ) : ℕ := ofChunksGo w 16 n rev fun v _ => v

/-- Fields of `netX`, most significant first. -/
def netXGo (shL fm1 Dq cODq : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | d :: ds, f :: fs, acc =>
    bindNat ((((f * (d >>> 32)) <<< shL) + cODq - (f <<< (shL + fm1))) / Dq) fun v =>
      netXGo shL fm1 Dq cODq ds fs (v :: acc)
  | _, _, acc => acc

/-- The largest net accepted by `bindFExScaled`. -/
def netX (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ) (F shL shR : ℕ) : ℕ :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat (F - 1) fun fm1 =>
  bindNat c.N fun N =>
  bindNat F fun s2 =>
  bindNat (F * c.n2) fun s1 =>
  bindNat (F * (c.n1 * c.n2)) fun s0 =>
  bindHV (evalFExS P i2 s0 s1 s2 e) fun R =>
  bindInt (liftS P s0 s1 s2 R ks d0 d1 d2) fun V =>
  bindNat (V + intShl (repFast N F : ℤ) fm1).toNat fun Q =>
  bindNat (((kf P ks).toNat * (d0.factorial * d1.factorial * d2.factorial)) <<< shR) fun Dq =>
  bindNat (c.O * Dq) fun cODq =>
    packLE c.W N (netXGo shL fm1 Dq cODq (digsFastSalted F 16 N Q) (fac3Fast d0 d1 d2) [])

/-- Fields of `netSum`, most significant first. -/
def netSumGo (extra Osum cO : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | e :: es, b :: bs, acc =>
    bindNat (((e >>> 32) + ((cO * b) <<< extra) - Osum * b) / (b <<< extra)) fun v =>
      netSumGo extra Osum cO es bs (v :: acc)
  | _, _, acc => acc

/-- The largest net accepted by `elevSumOK`. -/
def netSum (c : Cfg) (extra We : ℕ) (qs : List (Cfg × ℕ)) : ℕ :=
  bindNat c.N fun N =>
  bindNat (elevSumPiecesNat c We 0 qs) fun E =>
  bindNat ((qs.map fun q => q.1.O).sum) fun Osum =>
  bindListNat (binoms (c.n0 - 1)) fun b0 =>
  bindListNat (binoms (c.n1 - 1)) fun b1 =>
  bindListNat (binoms (c.n2 - 1)) fun b2 =>
    packLE c.W N (netSumGo extra Osum c.O (digsFastSalted We 16 N E)
      (b0.flatMap fun a => b1.flatMap fun b => bindNat (a * b) fun ab => b2.map fun d => ab * d) [])

/-- Fields of `netUp`, most significant first. -/
def netUpGo (k cOk off up : ℕ) : List ℕ → List ℕ → List ℕ
  | d :: ds, acc =>
    bindNat (((d >>> 32) + cOk + up - off) >>> k) fun v => netUpGo k cOk off up ds (v :: acc)
  | _, acc => acc

/-- The smallest net accepted by `bindUpFast`. -/
def netUp (c : Cfg) (k F : ℕ) (B : List Term) : ℕ :=
  bindNat c.N fun N =>
  bindNat (packedUpFast c F B).toNat fun Q =>
  bindNat (c.O <<< k) fun cOk =>
  bindNat (p2 (F - 1)) fun off =>
  bindNat (p2 k - 1) fun up =>
    packLE c.W N (netUpGo k cOk off up (digsFastSalted F 16 N Q) [])

end D4Packing.CasePairs.T2a.FastNet
