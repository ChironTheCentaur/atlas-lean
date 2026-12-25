"""Check the Lean reading of the lem:root(b) data against the deposit checker.

    python3 -I check_rows.py CHECKER_DIR FILE.json ...

For each file, builds the rows of the forms (b) from the Lean definitions of
`MarkedBound/Bridge/RootBData.lean` (G1R, G2R, G3R) read through the index map of
`Cases/Pairs/RootB/FileDataB.lean` (idxB), and compares them, as polynomials, with the deposit's
own `extra_rows` (checker/marked/fixed_steps/pair_28_20_n22_m5.py):

  constant        C       == sum_r n_r G1R(r)
  pair (r, s)     R_p     == N_p (G2R(r, s, x, v) + G2R(s, r, x, u))          (u, v the marks of p)
  triple t        R_t     == N_t sum_i [G3R(t_i, t_j, t_l, x_ij, x_il, x_jl, u_j, u_l)
                                        + G3R(t_i, t_l, t_j, x_il, x_ij, x_lj, u_l, u_j)] / 2 * 2

(the deposit's triple row for root i counts the unordered pair {j, l} once, with factor 2; the
Lean sum over ordered triples counts (i, j, l) and (i, l, j)). Exit 1 on any difference.
Self-tests: `--plant=ff` perturbs a further x further entry (root class 1, k = 0), `--plant=bf` a
block-of-class-0 x further entry (root class 0, k = 1, one side of the symmetric pair); each must
report a difference (ff: pair (1, 1) only; bf: triple (0, 0, 1) only, a class-0 root with a class-0
and a class-1 neighbour, since k = 1 has no anchor and pair rows pair a block with itself).
"""
import json
import sys
from itertools import combinations


def main(argv):
    plant = [a.split('=', 1)[1] if '=' in a else 'ff' for a in argv if a.startswith('--plant')]
    plant = plant[0] if plant else None
    argv = [a for a in argv if not a.startswith('--plant')]
    chk = argv[0]
    sys.path.insert(0, chk + '/fixed_steps')
    sys.path.insert(0, chk)
    import pair_28_20_n22_m5 as P            # noqa: E402
    from marked import projected             # noqa: E402
    from flint import fmpq_mpoly_ctx, Ordering, fmpq   # noqa: E402
    bad = 0
    for path in argv[1:]:
        data = json.load(open(path))
        cert = P.ExtraCertificate(data)
        C0, rows = P.extra_rows(cert)
        aug, ext = data['augdeg'], data['extra']
        c = len(data['n'])
        h = data['h']

        def blen(D, k):
            return max(0, D - k + 1)

        def blk3(r, k, s):            # s = 0..c-1 the classes, s = c the further block
            return blen(aug[r][s] if s < len(aug[r]) else -1, k)

        def off(r, k, s):
            return (1 if k == 0 else 0) + sum(blk3(r, k, s2) for s2 in range(s))

        FCLS = 1                      # the class with the further block (deposit: class 1)

        def idx(r, k, key):           # Lean idxB
            if key is None:
                return 0 if k == 0 else None
            fur, s, t = key
            if not fur:
                return off(r, k, s) + t if t < blk3(r, k, s) else None
            if s != FCLS:
                return None
            return off(r, k, c) + t if t < blk3(r, k, c) else None

        def FB(r, k, o, o2):          # Lean FB (0 outside)
            if r >= len(ext) or k >= len(ext[r]):
                return 0
            i, j = idx(r, k, o), idx(r, k, o2)
            if i is None or j is None:
                return 0
            v = ext[r][k][i][j]
            if plant == 'ff' and (r, k, i, j) == (1, 0, off(1, 0, c), off(1, 0, c)):
                v += 1          # further x further, root class 1, k = 0: pair (1, 1) only
            if plant == 'bf' and (r, k, i, j) == (0, 1, off(0, 1, 0), off(0, 1, c)):
                v += 1          # block of class 0 x further, root class 0, k = 1 (one side only)
            return v

        def nb(r):
            return len(ext[r]) if r < len(ext) else 0

        def degB(r, s):
            return aug[r][s] if r < len(aug) else -1

        # Lean G1R, G2R, G3R as polynomials
        R2 = fmpq_mpoly_ctx.get(('x', 'u', 'v'), Ordering.lex)
        x, u, v = R2.gens()
        R3 = fmpq_mpoly_ctx.get(('x', 'y', 'z', 'u0', 'u1', 'u2'), Ordering.lex)
        X, U = R3.gens()[:3], R3.gens()[3:]
        kmax = max(len(e) - 1 for e in ext)

        def blk(r, k, b1, s1, b2, s2, A, B):
            n1, n2 = blen(degB(r, s1), k), blen(degB(r, s2), k)
            return sum((A ** t1 * B ** t2 * FB(r, k, (b1, s1, t1), (b2, s2, t2))
                        for t1 in range(n1) for t2 in range(n2)), 0 * A)

        def anc(r, b, s, A):
            return sum((FB(r, 0, None, (b, s, t)) * A ** t for t in range(blen(degB(r, s), 0))), 0 * A)

        def G2R(r, s, A, b):
            tot = 0 * A
            for k in range(nb(r)):
                w = (1 - A * A) ** k
                tot += 2 * (anc(r, False, s, A) if k == 0 else 0) + blk(r, k, False, s, False, s, A, A) * w
                if h[s] > 0:
                    tot += b * (2 * (anc(r, True, s, A) if k == 0 else 0)
                                + (blk(r, k, False, s, True, s, A, A) + blk(r, k, True, s, False, s, A, A)
                                   + blk(r, k, True, s, True, s, A, A)) * w)
            return tot

        def G3R(r, s, t, A, B, Cz, b, d):
            H = projected(kmax, A, B, Cz)
            tot = 0 * A
            for k in range(nb(r)):
                inner = blk(r, k, False, s, False, t, A, B)
                if h[s] > 0:
                    inner += b * blk(r, k, True, s, False, t, A, B)
                if h[t] > 0:
                    inner += d * blk(r, k, False, s, True, t, A, B)
                tot += inner * H[k]
            return tot

        msgs = []
        C1 = sum(data['n'][r] * sum((FB(r, 0, None, None) if k == 0 else 0) for k in range(nb(r)))
                 for r in range(c))
        if C1 != C0:
            msgs.append('constant')
        for p in cert.pairs:
            r, s = p
            mine = cert.count(p) * (G2R(r, s, x, v) + G2R(s, r, x, u))
            if mine != rows[p]:
                msgs.append('pair %s' % (p,))
        E = {(0, 1): X[0], (0, 2): X[1], (1, 2): X[2]}

        def e(a, b):
            return E[(min(a, b), max(a, b))]
        for t in cert.triples:
            mine = 0 * X[0]
            for i in range(3):
                j, l = [a for a in range(3) if a != i]
                mine += G3R(t[i], t[j], t[l], e(i, j), e(i, l), e(j, l), U[j], U[l])
                mine += G3R(t[i], t[l], t[j], e(i, l), e(i, j), e(l, j), U[l], U[j])
            mine *= cert.count(t)
            if mine != rows[t]:
                msgs.append('triple %s' % (t,))
        print('%s %s: %d pairs, %d triples%s' % ('DIFF' if msgs else 'EQUAL', path, len(cert.pairs),
              len(cert.triples), (' (' + ', '.join(msgs) + ')') if msgs else ''), flush=True)
        bad |= bool(msgs)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
