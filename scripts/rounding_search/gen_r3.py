#!/usr/bin/env python3
"""BB5c R3: Nat-word certificates for RoundingSearch.FastLevel / FastData from the deposit's npz.

Usage: python3 -I gen_r3.py CERTDIR E0NUM E0DEN K1 OUTDIR PREFIX [--plant KIND] [--parents A:B]

Writes, for the step to level K1 (parents = alive matrices of level K1-1, or [[2]] for K1 = 2):
  OUTDIR/PREFIX_U.txt     level-K1 blocks of matrix codes (one Lean `List ℕ` per block)
  OUTDIR/PREFIX_par.txt   one word list per parent (decodeParent K1)
  OUTDIR/PREFIX_lag.txt   one word list per block (decodeLags K1)
  OUTDIR/PREFIX_meta.json counts, sha256 of the npz, block size, parent order
The Lean modules are assembled from these by mklean_r3.py.

Every certificate is checked here by an exact integer mirror of the Lean test before it is
written: the chain of FastCount (bordering formula + entrywise check, tdiv), borderCount, endsOK,
sumSq > 8 beta with Fractions, and the Lagrangian bound with Fractions. A certificate the mirror
rejects stops the run. No number is typed: matrices, bits, permutations, signs, Y come from the
npz files; thresholds are odd dyadics a/2^e chosen from numpy eigenvalues and then checked.
--plant flipbit|threshold|perm: corrupt one certificate of the first parent that has one (the
mirror is skipped for that item) for the planted controls.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
import numpy as np

WORD = 376
BS = 64  # matrices per block


# ---------------------------------------------------------------- integer mirror of FastCount
def tdiv(n, d):
    q = abs(n) // abs(d)
    return q if (n >= 0) == (d > 0) else -q


def comb(v, X):
    """Sum_l v_l X_l (rows of X), as FastCount.comb (length of the rows used)."""
    out = []
    for s, r in zip(v, X):
        if s == 0:
            continue
        sr = [s * x for x in r]
        if not out:
            out = sr
        else:
            m = max(len(out), len(sr))
            out = [(out[i] if i < len(out) else 0) + (sr[i] if i < len(sr) else 0) for i in range(m)]
    return out


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


class Chain:
    """States of FastCount.chain f a e N: entry n is the block of size n + 1 (or stops)."""

    def __init__(self, f, a, e, N):
        pe, pe2 = 2 ** e, 4 ** e
        X, d, cnt = [], 1, 0
        self.st = []
        for n in range(N):
            v = [f(n, j) for j in range(n)]
            cc = pe * f(n, n) - a
            cv = comb(v, X)
            Q = cc * d - pe2 * dot(v, cv)
            if Q == 0:
                break
            c = cnt + 1 if (Q > 0) == (d > 0) else cnt
            w = [pe * x for x in cv] + [0] * (n - len(cv))
            Xn = []
            for i in range(n):
                row = X[i]
                Xn.append([tdiv(Q * row[j] + w[i] * w[j], d) for j in range(n)] + [-w[i]])
            Xn.append([-x for x in w] + [d])
            # entrywise check (2^e A - a I) Xn = Q I, as verAll
            ok = True
            for i in range(n + 1):
                for j in range(n + 1):
                    s = sum(f(i, l) * Xn[l][j] for l in range(n + 1))
                    if pe * s - a * Xn[i][j] != (Q if i == j else 0):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                raise RuntimeError("bordering check failed")
            X, d, cnt = Xn, Q, c
            self.st.append((X, d, cnt))


def border_count(e, a, st, rho):
    X, d, cnt = st
    Q = (2 ** e * 2 - a) * d - 4 ** e * dot(rho, comb(rho, X))
    if Q == 0:
        return None
    return cnt + 1 if (Q > 0) == (d > 0) else cnt


def oddb(x, e):
    a = int(np.floor(x * 2 ** e))
    return a - 1 if a % 2 == 0 else a


def odda(x, e):
    a = int(np.ceil(x * 2 ** e))
    return a + 1 if a % 2 == 0 else a


def side_ok(l, upper, t):
    return t < 0 if upper else (l >= 4 and t > 0)


# ---------------------------------------------------------------- bit writer (mirror of Rd)
class W:
    """Mirror of FastData.rd: fields never cross words; the first field starts the first word."""

    def __init__(self):
        self.words = []
        self.cur = 0
        self.used = 0
        self.started = False
        self.total = 0

    def put(self, w, x):
        assert 0 <= x < (1 << w) and 1 <= w <= WORD, (w, x)
        if not self.started:
            self.started = True
        elif self.used + w > WORD:
            self.words.append(self.cur)
            self.cur, self.used = 0, 0
        self.cur |= x << self.used
        self.used += w
        self.total += w

    def done(self):
        if self.started:
            self.words.append(self.cur)
        return self.words


def zig(a):
    return 2 * a if a >= 0 else -2 * a - 1


def bits_for(n):
    return max(1, int(n).bit_length())


# ---------------------------------------------------------------- the generator
def mat_code(M, n):
    c = 0
    for i in range(n):
        for j in range(n):
            x = int(M[i][j])
            dgt = 3 if x == -1 else x
            assert dgt in (0, 1, 2, 3)
            c |= dgt << (2 * (i * n + j))
    return c


def put_grid(wr, grid):
    wa = bits_for(max([zig(a) for a, _ in grid] + [1]))
    wr.put(6, wa)
    wr.put(16, len(grid))
    for a, e in grid:
        wr.put(wa, zig(a))
        wr.put(6, e)


def choose_ends(mu, accept, count, emax=60):
    """Ends (l, upper, a, e) with uniform e, counts certified by `count(a, e, l, upper)`."""
    n = len(mu)
    for e in range(1, emax):
        ends = []
        for l in range(n):
            if l >= 4 and mu[l] > 0:
                a = oddb(mu[l], e)
                if a > 0 and count(a, e, l, False):
                    ends.append((l, False, a, e))
            elif mu[l] < 0:
                a = odda(mu[l], e)
                if a < 0 and count(a, e, l, True):
                    ends.append((l, True, a, e))
        if accept(ends):
            return ends
    raise RuntimeError("no ends")


def choose_ends_reuse(mu, b, count, grid, emax=60):
    """Ends for sum t_l^2 > b, preferring thresholds already in `grid` (dict (a, e) -> idx).
    For each usable eigenvalue, the existing point of the right sign closest to it from inside
    (|t| < |mu|) whose count certifies; then new points at the smallest e that make the sum pass."""
    n = len(mu)
    use = [l for l in range(n) if (l >= 4 and mu[l] > 0) or mu[l] < 0]
    best = {}
    pts = sorted(grid, key=lambda x: F(x[0], 2 ** x[1]))
    for l in use:
        up = mu[l] < 0
        cands = []
        for (a, e) in pts:
            t = a / 2 ** e
            if up and t < 0 and t > mu[l] - 1e-12 * 0:  # mu < t < 0
                if t > mu[l]:
                    cands.append((abs(t), a, e))
            if (not up) and t > 0 and t < mu[l]:
                cands.append((t, a, e))
        cands.sort(reverse=True)
        for (_, a, e) in cands[:3]:
            if count(a, e, l, up):
                best[l] = (l, up, a, e)
                break
    cur = [best[l] for l in use if l in best]
    if sum_sq(cur) > b:
        return cur
    for e in range(1, emax):
        ends = []
        for l in use:
            up = mu[l] < 0
            a = odda(mu[l], e) if up else oddb(mu[l], e)
            newt = F(a, 2 ** e)
            old = best.get(l)
            if old is not None and F(old[2], 2 ** old[3]) ** 2 >= newt ** 2:
                ends.append(old)
                continue
            if (a < 0 if up else a > 0) and count(a, e, l, up):
                ends.append((l, up, a, e))
            elif old is not None:
                ends.append(old)
        if sum_sq(ends) > b:
            # drop new points not needed: try reverting each new end to its old point
            for i, x in enumerate(ends):
                o = best.get(x[0])
                if o is not None and o != x:
                    trial = ends[:i] + [o] + ends[i + 1:]
                    if sum_sq(trial) > b:
                        ends = trial
            return ends
    raise RuntimeError("no ends")


def sum_sq(ends):
    return sum((F(a, 2 ** e) ** 2 for _, _, a, e in ends), F(0))


PSPLIT = int(os.environ.get('R3_PSPLIT', '800'))   # bits of a parent before it is split
PIECE = int(os.environ.get('R3_PIECE', '800'))     # bits of a piece of a split parent


def enc_parent(pb, disc, child, wb, wo):
    """Words of decodeParent: the grid (the points of the ends of disc, first use first), bits,
    discards, children."""
    gidx = {}
    for ends in disc:
        for (l, up, a, e) in ends:
            gidx.setdefault((a, e), len(gidx))
    gl = sorted(gidx, key=lambda x: gidx[x])
    wr = W()
    put_grid(wr, gl)
    wr.put(24, len(pb))
    for x in pb:
        wr.put(1, x)
    wr.put(24, len(disc))
    wg = bits_for(len(gl))
    wr.put(5, wg)
    for ends in disc:
        wr.put(4, len(ends))
        for (l, up, a, e) in ends:
            wr.put(4, l)
            wr.put(1, int(up))
            wr.put(wg, gidx[(a, e)])
    wr.put(24, len(child))
    wr.put(5, wb)
    wr.put(5, wo)
    for (bi, oi, pl, sl) in child:
        wr.put(wb, bi)
        wr.put(wo, oi)
        for x in pl:
            wr.put(4, x)
        for s in sl:
            wr.put(1, 1 if s == -1 else 0)
    return wr.done()


def ext_rows(rows):
    """Mirror of extendRows."""
    return ([r + (-1,) for r in rows if any(r)] + [r + (0,) for r in rows]
            + [r + (1,) for r in rows])


def sub_bfs(m0, m1, rows, cinfo, disc):
    """Replay of runStagesG over the stages m0..m1-1 from rows: bits, discards, final rows."""
    bits, dl = [], []
    for m in range(m0, m1):
        kept = []
        for r in ext_rows(rows):
            b, di = cinfo[r]
            bits.append(b)
            if b:
                kept.append(r)
            else:
                dl.append(disc[di])
        rows = kept
    return bits, dl, rows


def split_parent(k, pb, disc, child, cinfo, final_rows, wb, wo, stats):
    """A parent as a head (stages < m0, no children) and pieces of the rows of stage m0:
    'S m0 H hexwords... ; c hexwords... ; c hexwords...' with c the number of rows of a piece."""
    cidx = {r: c for r, c in zip(final_rows, child)}
    best = None
    for m0 in range(1, k):
        hb, hd, R = sub_bfs(0, m0, [()], cinfo, disc)
        sizes = [len(sub_bfs(m0, k, [r], cinfo, disc)[0]) for r in R]
        cost = max([len(hb)] + sizes)
        if best is None or cost < best[0]:
            best = (cost, m0, hb, hd, R, sizes)
        if cost <= PIECE:
            break
    cost, m0, hb, hd, R, sizes = best
    groups, cur, acc = [], [], 0
    for r, sz in zip(R, sizes):
        if cur and acc + sz > PIECE:
            groups.append(cur)
            cur, acc = [], 0
        cur.append(r)
        acc += sz
    if cur:
        groups.append(cur)
    out = ["S", str(m0), "H"] + ["%x" % w for w in enc_parent(hb, hd, [], wb, wo)]
    allbits = len(hb)
    for g in groups:
        bits, dl, fr = sub_bfs(m0, k, g, cinfo, disc)
        allbits += len(bits)
        out += [";", str(len(g))] + ["%x" % w for w in enc_parent(bits, dl, [cidx[r] for r in fr],
                                                               wb, wo)]
    assert allbits == len(pb)
    stats['split'] = stats.get('split', 0) + 1
    stats['pieces'] = stats.get('pieces', 0) + len(groups)
    return " ".join(out)


def main():
    cdir, en, ed, k1, outdir, prefix = (sys.argv[1], int(sys.argv[2]), int(sys.argv[3]),
                                        int(sys.argv[4]), sys.argv[5], sys.argv[6])
    plant = sys.argv[sys.argv.index('--plant') + 1] if '--plant' in sys.argv else None
    prange = None
    if '--parents' in sys.argv:
        lo, hi = sys.argv[sys.argv.index('--parents') + 1].split(':')
        prange = (int(lo), int(hi))
    E0 = F(en, ed)
    cap = F(891, 1024)
    k = k1 - 1
    if k1 == 2:
        level = [np.array([[2]])]
    else:
        z = np.load(os.path.join(cdir, "level_%02d.npz" % (k1 - 1)))
        level = [z['U'][i] for i in range(len(z['U'])) if z['alive'][i]]
    path = os.path.join(cdir, "level_%02d.npz" % k1)
    shas = {os.path.basename(path): hashlib.sha256(open(path, 'rb').read()).hexdigest()}
    if k1 > 2:
        pp = os.path.join(cdir, "level_%02d.npz" % (k1 - 1))
        shas[os.path.basename(pp)] = hashlib.sha256(open(pp, 'rb').read()).hexdigest()
    z = np.load(path)
    assert F(int(z['e0'][0]), int(z['e0'][1])) == E0 and F(int(z['cap'][0]), int(z['cap'][1])) == cap
    q = int(z['q'][0])
    beta = E0 * k1 * (k1 - 1) / 132
    b8 = 8 * beta
    poff, coff, nb = z['poff'], z['coff'], int(z['nb'][0])
    bits = np.unpackbits(z['bits'])[:nb]
    U, alive, Y = z['U'], z['alive'], z['Y']
    cidx, cperm, csign = z['cidx'], z['cperm'], z['csign']
    assert len(poff) == len(level) + 1
    os.makedirs(outdir, exist_ok=True)
    planted = None
    # level blocks
    nU = len(U)
    blocks = [list(range(s, min(s + BS, nU))) for s in range(0, nU, BS)]
    with open(os.path.join(outdir, prefix + "_U.txt"), 'w') as f:
        for B in blocks:
            f.write(" ".join("%x" % ((mat_code(U[i], k1) << 1) | int(alive[i])) for i in B) + "\n")
    wb = bits_for(len(blocks))
    wo = bits_for(BS)
    # parents
    stats = dict(parents=len(level), bits=nb, disc=0, ends=0, grid=0, children=0, chains=0)
    pbits = []
    pstat = []
    pr = range(len(level)) if prange is None else range(*prange)
    fpar = open(os.path.join(outdir, prefix + "_par.txt"), 'w')
    for p in pr:
        P = [[int(x) for x in row] for row in level[p]]
        f = lambda i, j: P[i][j]
        pb = [int(x) for x in bits[poff[p]:poff[p + 1]]]
        chains = {}
        grid = {}

        def chain_at(a, e):
            if (a, e) not in chains:
                chains[(a, e)] = Chain(f, a, e, k)
                stats['chains'] += 1
            return chains[(a, e)]

        rows = [()]
        t = 0
        disc = []
        cinfo = {}
        for m in range(k):
            new = ([r + (-1,) for r in rows if any(r)] + [r + (0,) for r in rows]
                   + [r + (1,) for r in rows])
            kept = []
            for r in new:
                bit = pb[t]
                t += 1
                if bit:
                    kept.append(r)
                    cinfo[r] = (1, None)
                    continue
                T = [[P[i][j] for j in range(m + 1)] + [r[i]] for i in range(m + 1)] + [list(r) + [2]]
                mu = sorted(np.linalg.eigvalsh(np.array(T, dtype=float)).tolist(), reverse=True)
                rho = list(r)

                def count(a, e, l, upper, m=m, rho=rho):
                    ch = chain_at(a, e)
                    if m >= len(ch.st):
                        return False
                    c = border_count(e, a, ch.st[m], rho)
                    return c is not None and (c <= l if upper else l < c)

                ends = choose_ends_reuse(mu, b8, count, grid)
                for (l, up, a, e) in ends:
                    assert side_ok(l, up, F(a, 2 ** e))
                    grid.setdefault((a, e), len(grid))
                disc.append(ends)
                cinfo[r] = (0, len(disc) - 1)
                stats['disc'] += 1
                stats['ends'] += len(ends)
            rows = kept
        assert t == len(pb)
        pbits.append(len(pb))
        c0, c1 = int(coff[p]), int(coff[p + 1])
        assert len(rows) == c1 - c0
        child = []
        for j in range(c0, c1):
            ci = int(cidx[j])
            pl = [int(x) for x in cperm[j]][:k1]
            sl = [int(x) for x in csign[j]][:k1]
            # mirror of signedPermB on the indices < k1
            C = [[P[i][jj] for jj in range(k)] + [rows[j - c0][i]] for i in range(k)] + \
                [list(rows[j - c0]) + [2]]
            assert sorted(pl) == list(range(k1)) and all(s in (1, -1) for s in sl)
            assert all(int(U[ci][i][jj]) == sl[i] * sl[jj] * C[pl[i]][pl[jj]]
                       for i in range(k1) for jj in range(k1))
            child.append((ci // BS, ci % BS, pl, sl))
        stats['grid'] += len(grid)
        stats['children'] += len(child)
        gl = sorted(grid, key=lambda x: grid[x])
        pstat.append((len(pb), len(disc), sum(len(x) for x in disc), len(gl), len(child)))
        # plants
        if plant == 'flipbit' and planted is None and disc:
            i0 = pb.index(0)
            pb[i0] = 1
            planted = ('flipbit', p, i0)
        if plant == 'threshold' and planted is None and disc:
            # move the first end of the first discard across its eigenvalue (same e)
            l, up, a, e = disc[0][0]
            a2 = a + 4 if up else a - 4
            disc[0] = [(l, up, a2, e)] + disc[0][1:]
            grid[(a2, e)] = len(gl)
            gl.append((a2, e))
            planted = ('threshold', p, l, up, a, a2, e)
        if plant == 'perm' and planted is None and child:
            for jj, (bi, oi, pl, sl) in enumerate(child):
                pl2 = pl[:]
                pl2[0], pl2[1] = pl2[1], pl2[0]
                r = rows[jj]
                C = [[P[i][j] for j in range(k)] + [r[i]] for i in range(k)] + [list(r) + [2]]
                Ui = U[bi * BS + oi]
                if any(int(Ui[i][j]) != sl[i] * sl[j] * C[pl2[i]][pl2[j]]
                       for i in range(k1) for j in range(k1)):
                    child[jj] = (bi, oi, pl2, sl)
                    planted = ('perm', p, jj)
                    break
        final_rows = rows
        if len(pb) > PSPLIT and plant is None:
            fpar.write(split_parent(k, pb, disc, child, cinfo, final_rows, wb, wo, stats) + "\n")
        else:
            fpar.write(" ".join("%x" % w for w in enc_parent(pb, disc, child, wb, wo)) + "\n")
    fpar.close()
    # Lagrangian certificates, one stream per block
    dead_pos = {}
    for i in range(nU):
        if not alive[i]:
            dead_pos[i] = len(dead_pos)
    assert len(dead_pos) == len(Y)
    stats['lag'] = len(dead_pos)
    stats['lag_ends'] = 0
    flag = open(os.path.join(outdir, prefix + "_lag.txt"), 'w')
    lagcost = []
    for B in blocks:
        wr = W()
        wr.put(16, len(B))
        lagcost.append([])
        for i in B:
            lagcost[-1].append(wr.total)
            if alive[i]:
                wr.put(1, 0)
                continue
            Ui = [[int(x) for x in row] for row in U[i]]
            yi = [[int(x) for x in row] for row in Y[dead_pos[i]]]
            n = k1
            assert all(yi[r][c] == yi[c][r] for r in range(n) for c in range(n))
            fT = lambda r, c: (Ui[r][c] << q) - yi[r][c]
            T = [[fT(r, c) for c in range(n)] for r in range(n)]
            mu = sorted(np.linalg.eigvalsh(np.array(T, dtype=float)).tolist(), reverse=True)
            lin = F(0)
            sq = 0
            for r in range(n):
                for c in range(n):
                    sq += yi[r][c] ** 2
                    if r == c or yi[r][c] == 0:
                        continue
                    l = Ui[r][c]
                    if yi[r][c] > 0:
                        Bv = cap if l == 1 else (F(1, 4) if l == 0 else F(-1, 4))
                    else:
                        Bv = F(1, 4) if l == 1 else (F(-1, 4) if l == 0 else -cap)
                    lin += yi[r][c] * (F(l, 2) - Bv)
            rest = lin / (2 * 2 ** q) - F(sq, 8 * 4 ** q)
            lchains = {}

            def lcount(a, e, l, upper):
                if (a, e) not in lchains:
                    lchains[(a, e)] = Chain(fT, a, e, n)
                ch = lchains[(a, e)]
                if len(ch.st) < n:
                    return False
                c = ch.st[n - 1][2]
                return c <= l if upper else l < c

            ends = choose_ends(mu, lambda E: sum_sq(E) / (2 * 4 ** (q + 1)) + rest > beta, lcount)
            stats['lag_ends'] += len(ends)
            lgrid = {}
            for (l, up, a, e) in ends:
                lgrid.setdefault((a, e), len(lgrid))
            gl = sorted(lgrid, key=lambda x: lgrid[x])
            wr.put(1, 1)
            wy = bits_for(max(zig(x) for row in yi for x in row))
            wr.put(6, wy)
            for r in range(n):
                for c in range(n):
                    if yi[r][c] == 0:
                        wr.put(1, 0)
                    else:
                        wr.put(1, 1)
                        wr.put(wy, zig(yi[r][c]))
            put_grid(wr, gl)
            wg = bits_for(len(gl))
            wr.put(5, wg)
            wr.put(4, len(ends))
            for (l, up, a, e) in ends:
                wr.put(4, l)
                wr.put(1, int(up))
                wr.put(wg, lgrid[(a, e)])
        lagcost[-1] = [b - a for a, b in zip(lagcost[-1], lagcost[-1][1:] + [wr.total])]
        flag.write(" ".join("%x" % w for w in wr.done()) + "\n")
    flag.close()
    meta = dict(k1=k1, q=q, E0=[en, ed], sha256=shas, block=BS, nblocks=len(blocks),
                parents=list(pr), pbits=pbits, lagcost=lagcost, pstat=pstat, stats=stats, planted=planted)
    json.dump(meta, open(os.path.join(outdir, prefix + "_meta.json"), 'w'), indent=1)
    print(json.dumps(stats), "planted", planted)


if __name__ == '__main__':
    main()
