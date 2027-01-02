import sys, os, io, json, tarfile, hashlib, re
atl, out = sys.argv[1], sys.argv[2]
sys.path.insert(0, atl + '/scripts/jaswal_ladder/wire'); os.chdir(atl); import wire_cut
M = 'MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs'
c = open(M + '/T2d/Certs.lean').read(); b = c[c.index('def Triples241 : Prop :='):]; b = b[:b.index('\n\n')]
s = re.findall(r'FP2_([0-9_]+)\.TriplesOK', b)[0]; F = 'P2_' + s; T = '000'
cids = sorted({'T%s_%s_c%s' % (T, n[1:], cc.rsplit('_', 1)[1]) for n, _, cs in wire_cut.table(F, T) for cc in cs})
def addcell(tf, cid):
    files = {'K%s_D.lean' % cid[1:]: ('-- fake %s D\n' % cid).encode(), 'K%s_P0.lean' % cid[1:]: ('-- fake %s P0\n' % cid).encode()}
    z = io.BytesIO()
    with tarfile.open(fileobj=z, mode='w:gz') as zt:
        for n, d in files.items(): ti = tarfile.TarInfo(n); ti.size = len(d); zt.addfile(ti, io.BytesIO(d))
    rec = json.dumps({'cid': cid, 'sha': {n: hashlib.sha256(d).hexdigest() for n, d in files.items()}}).encode()
    for n, d in ((cid + '.done', rec), ('mods/%s.tgz' % cid, z.getvalue())):
        ti = tarfile.TarInfo(n); ti.size = len(d); tf.addfile(ti, io.BytesIO(d))
os.makedirs(out + '/save', exist_ok=True)
h = len(cids) // 2
with tarfile.open(out + '/save/%s_%s.tar' % (F, T), 'w') as tf:
    for c_ in cids[:h + 2]: addcell(tf, c_)          # 2 cells also in the bigside tar (identical)
with tarfile.open(out + '/save/%s_%s_s0.tar' % (F, T), 'w') as tf:
    for c_ in cids[h:]: addcell(tf, c_)
print(s, T, len(cids))
