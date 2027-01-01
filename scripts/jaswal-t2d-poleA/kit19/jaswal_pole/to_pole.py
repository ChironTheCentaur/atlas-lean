"""to_pole.py FILE.lean... : rewrite a generated FastFEx Tab / chart / cell module from the in-place pole
variant (#1139, or gen_tab_fex.py / gen_chart_fex.py output) to engine B + the FExPole add-on.
Only names change; every number and certificate stays byte-identical. Prints the count of each rewrite.
Tab:   import T2a.W19.FExBridge -> T2a.W19.FExPole;  fastTab.matches -> fastTab.matchesP
Chart: chartFExOK -> chartFExOKP;  chartOK_of_FEx(_pieces) -> ..P;  cellOK_of_cutPieces(_groups) -> ..P"""
import re, sys
R = [(r'Cases\.Pairs\.T2a\.W19\.FExBridge\b', 'Cases.Pairs.T2a.W19.FExPole'),
     (r'\.matches\b(?!P)', '.matchesP'),
     (r'\bchartFExOK\b(?!P)', 'chartFExOKP'),
     (r'\bchartOK_of_FEx_pieces\b(?!P)', 'chartOK_of_FEx_piecesP'),
     (r'\bchartOK_of_FEx\b(?!P|_)', 'chartOK_of_FExP'),
     (r'\bcellOK_of_cutPieces_groups\b(?!P)', 'cellOK_of_cutPieces_groupsP'),
     (r'\bcellOK_of_cutPieces\b(?!P|_)', 'cellOK_of_cutPiecesP')]
for f in sys.argv[1:]:
    s = open(f).read(); n = []
    for a, b in R:
        s, k = re.subn(a, b, s); n.append(k)
    open(f, 'w').write(s); print(f, n)
