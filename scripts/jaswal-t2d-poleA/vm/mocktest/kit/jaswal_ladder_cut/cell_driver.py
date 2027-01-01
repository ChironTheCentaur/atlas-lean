import sys, os, json, time
F, T, C = sys.argv[1], sys.argv[2], sys.argv[4]
st = '%s/cells/%s/%s' % (os.environ['LCUT_ROOT'], F, T); os.makedirs(st, exist_ok=True)
open(os.environ['MOCKLOG'], 'a').write('%s %s %s heavy=%s\n' % (F, T, C, os.environ.get('LCUT_HEAVY', '')))
time.sleep(0.2)
if C.endswith('j0_c0') and F == 'A_2_398_2_410' and not os.environ.get('LCUT_HEAVY'):
    open(st + '/heavy_%s_%s.txt' % (F, T), 'a').write(C + ' boxes=1 fail=5 maxdepth=40\n'); open(st + '/' + C + '.fail', 'w').write('GEN\n'); sys.exit(0)
json.dump({'cid': C, 'sha': {}, 'build': []}, open(st + '/' + C + '.done', 'w'))
