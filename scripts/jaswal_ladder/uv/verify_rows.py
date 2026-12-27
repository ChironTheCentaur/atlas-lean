#!/usr/bin/env python3
"""Check that each split row (args) has every file ok in the driver state on its committed sha256, and charts0 ok.
Prints VERIFY PASS or VERIFY FAIL. Run from the atlas-lean root; state path in UV_STATE or the default runs folder."""
import json, hashlib, os, sys
st={}
for l in open(os.environ.get('UV_STATE', '/mnt/project-files/board-1215-sidework/BB7-T2c/uv/runs/uv/state.jsonl')):
    r=json.loads(l)
    if r.get('stage') in ('part','axioms'): st[(r['stage'],r['mod'])]=(r['src_sha'], r['ok'])
D='MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/UV'
allok=True
for row in sys.argv[1:]:
    files=[D+'/'+row+'.lean']+[D+'/'+row+'/'+f for f in sorted(os.listdir(D+'/'+row))]
    bad=sum(1 for f in files if st.get(('part',f[:-5].replace('/','.')))!=(hashlib.sha256(open(f,'rb').read()).hexdigest(),True))
    top=D.replace('/','.')+'.'+row
    a=st.get(('axioms',top),(None,None))
    ok = bad==0 and a==(hashlib.sha256(open(D+'/'+row+'.lean','rb').read()).hexdigest(),True)
    allok&=ok; print(row, len(files), 'files', 'OK' if ok else 'BAD')
print('VERIFY', 'PASS' if allok else 'FAIL')
