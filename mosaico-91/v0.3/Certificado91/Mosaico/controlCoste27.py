"""Compara los índices literales de cada fila del objeto Sistema con la tabla original."""
from pathlib import Path
import re
from collections import Counter
root=Path(__file__).resolve().parent.parent
def carga(s):return (root/s).read_text(encoding='utf-8-sig')
if not __debug__:raise ValueError('No usar -O')
t=carga('lean/Coste27.lean')
assert '⟨104,[1,2,3,4,c.theta,c.K,c.U,c.E,c.S],filas⟩' in t
c=['1','2','3','4',r'\Theta','K','U','E','S']
sim=['e','p']+['y_{'+str(i)+'}' for i in range(2,107) if i!=42]+c
assert len(sim)==115
filas=re.findall(r'⟨(true|false),([0-9]+),([0-9]+),([0-9]+)⟩,? -- A([0-9]+)', t)
ref=[tuple(v.strip() for v in l.split('|')[1:3]) for l in carga('Referencias/Sistema91.md').splitlines() if l.startswith('| A')]
assert len(filas)==len(ref)==91
assert [int(r[4]) for r in filas]==[i for i in range(1,93) if i!=3]
count=Counter()
uso=Counter()
for (s,a,b,z,idx),(fila,eq) in zip(filas,ref):
    op='+' if s=='true' else r'\cdot'
    assert 'A'+idx==fila
    canon='$'+sim[int(a)]+op+sim[int(b)]+'='+sim[int(z)]+'$'
    assert canon==eq.replace(' ',''),(fila,canon,eq)
    count[op]+=1
    uso.update((int(a),int(b),int(z)))
assert count['+']==38 and count[r'\cdot']==53
assert set(uso)==set(range(115))
print('91 filas idénticas después de renumerar los testigos.')
print('38 sumas y 53 productos. Se usan los 115 identificadores.')
print('Parámetros 0 y 1. Testigos 2 a 105. Constantes 106 a 114.')
print('La tabla usa cada parámetro en',uso[0], 'y',uso[1],'posiciones, respectivamente.')

