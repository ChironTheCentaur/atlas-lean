import sys, os, io, tarfile, shutil, json, hashlib
good, out, kind = sys.argv[1:4]
shutil.rmtree(out, ignore_errors=True); shutil.copytree(good, out)
S = out + '/save'; A = S + '/P2_115246_2_135_000.tar'; B = S + '/P2_115246_2_135_000_s0.tar'
def rewrite(path, fn):
    with tarfile.open(path) as tf: mem = [(ti.name, tf.extractfile(ti).read()) for ti in tf]
    mem = fn(mem)
    with tarfile.open(path, 'w') as tf:
        for n, d in mem: ti = tarfile.TarInfo(n); ti.size = len(d); tf.addfile(ti, io.BytesIO(d))
def retgz(b, f):
    with tarfile.open(fileobj=io.BytesIO(b), mode='r:gz') as z: fs = [(zi.name, z.extractfile(zi).read()) for zi in z]
    fs = f(fs); o = io.BytesIO()
    with tarfile.open(fileobj=o, mode='w:gz') as z:
        for n, d in fs: ti = tarfile.TarInfo(n); ti.size = len(d); z.addfile(ti, io.BytesIO(d))
    return o.getvalue()
if kind == 'sha':      # one module byte changed, record unchanged
    rewrite(A, lambda m: [(n, retgz(d, lambda fs: [(fs[0][0], fs[0][1] + b'x')] + fs[1:]) if n.endswith('.tgz') and i == 1 else d) for i, (n, d) in enumerate(m)])
elif kind == 'dup':    # the last cell of A (also in B) gets different bytes in B, with a matching record
    with tarfile.open(A) as tf: last = [ti.name for ti in tf if ti.name.endswith('.done')][-1][:-5]
    def f(m):
        r = []
        for n, d in m:
            if n == 'mods/%s.tgz' % last: d = retgz(d, lambda fs: [(fs[0][0], fs[0][1] + b'y')] + fs[1:])
            r.append((n, d))
        tg = dict(r)['mods/%s.tgz' % last]
        with tarfile.open(fileobj=io.BytesIO(tg), mode='r:gz') as z: sh = {zi.name: hashlib.sha256(z.extractfile(zi).read()).hexdigest() for zi in z}
        return [(n, json.dumps({'cid': last, 'sha': sh}).encode() if n == last + '.done' else d) for n, d in r]
    rewrite(B, f)
elif kind == 'missing':  # one cell in neither tar
    with tarfile.open(B) as tf: last = [ti.name for ti in tf if ti.name.endswith('.done')][-1][:-5]
    rewrite(B, lambda m: [(n, d) for n, d in m if last not in n])
elif kind == 'torn':
    sz = os.path.getsize(B); open(B, 'r+b').truncate(sz // 2)
elif kind == 'name':
    os.rename(B, S + '/P2_115246_2_135_000_big.tar')
elif kind == 'repsha':
    p = sorted(f for f in os.listdir(out + '/replay') if f != 'SHA256SUMS')[0]; d = bytearray(open(out + '/replay/' + p, 'rb').read()); d[5] ^= 1; open(out + '/replay/' + p, 'wb').write(d)
elif kind == 'repextra':
    open(out + '/replay/stray.part', 'wb').write(b'z')
elif kind == 'reppath':
    for f in os.listdir(out + '/replay'): os.remove(out + '/replay/' + f)
    o = io.BytesIO()
    with tarfile.open(fileobj=o, mode='w:gz') as z:
        for n in ('lib/lean/X/a.olean', '../evil.txt'):
            ti = tarfile.TarInfo(n); ti.size = 1; z.addfile(ti, io.BytesIO(b'e'))
    open(out + '/replay/p00', 'wb').write(o.getvalue())
    open(out + '/replay/SHA256SUMS', 'w').write('%s  p00\n' % hashlib.sha256(o.getvalue()).hexdigest())
