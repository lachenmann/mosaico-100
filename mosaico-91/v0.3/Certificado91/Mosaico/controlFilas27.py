"""Auditoría de filas, identificadores y recuentos. Requiere solo la biblioteca estándar de Python."""
from pathlib import Path
from collections import Counter
import re
import sys

if not __debug__:
    raise ValueError("Ejecutar sin optimización.")
here = Path(__file__).resolve().parent
d = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent

def source(filename):
    return Path(filename).read_text(encoding='utf-8-sig')

ref = source(d/'Referencias'/'Sistema91.md')
prefix = source(d/'lean'/'Tramo26.lean')
suffix = source(here/'Tabla27.lean' if (here/'Tabla27.lean').exists() else d/'lean'/'Tabla27.lean')

def token(x):
    return re.sub(r'y_\{(\d+)\}',r'y\1', x).replace(r'\cdot ', '*').replace(r'\Theta','theta')

def split(x):
    w = re.fullmatch(r'(\w+)([+*])(\w+)=(\w+)',x)
    if not w:
        raise ValueError(x)
    return w.groups()

def unique(rows):
    pairs = [(int(i), split(e)) for i,e in rows]
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)

written = unique((n,token(e)) for n,e in re.findall(r'^\| A(\d{3}) \| \$(.+?)\$ \|$',ref,re.M))
assert list(written)==[n for n in range(1,93) if n!=3]
name = dict(zip('R W J gr gd t u G C gc X Y'.split(),['y'+str(i) for i in range(2,14)]))
name.update(Q='y40',a='y58',b='y62',m='y65')
def rename(x):
    return re.sub(r'\b\w+\b',lambda m:name.get(m[0],m[0]), x.replace('c.','').replace('v.',''))

before = unique((n,rename(e)) for e,n in re.findall(r'^  (\S+)(?: ∧)? -- A(\d{3})$',prefix,re.M))
rows = re.findall(r'^  a(\d+) : (\S+) -- A(\d{3})$',suffix,re.M)
assert all(int(i)==int(n) for i,e,n in rows)
after = unique((n,rename(e)) for i,e,n in rows)
assert list(before)==[n for n in range(1,35) if n!=3] and list(after)==list(range(35,93))
assert {**before, **after}==written
prefix_part=prefix.split('def Primeras',1)[1].split('-- A001',1)[0]
positive_first = [name.get(x,x) for x in re.findall(r'0<(\w+)',prefix_part)]
positive_last = [f'y{j}' for i,j in re.findall(r'^  p(\d+) : 0<v\.y(\d+)$',suffix,re.M) if i==j]
fields = re.findall(r'^  (y\d+) : α$',suffix,re.M)
assert fields==positive_last
assert len(positive_first)==38 and len(positive_last)==66
assert Counter(positive_first+positive_last)==Counter('y'+str(i) for i in range(2,107) if i!=42)
def used(rows):
    return {x for row in rows.values() for x in row if x.startswith('y')}
assert used(before)==set(positive_first)
assert used(after)==set(positive_last)|{'y4','y58','y65'}
assert set(x for row in written.values() for x in row)-used(written)=={
    'e','p','1','2','3','4','K','U','E','S','theta','+','*'}
for label,rows,plus,times in [('A001–A034 sin A003',before,16,17),('A035–A092',after,22,36),('Sistema',written,38,53)]:
    counted = Counter(row[1] for row in rows.values())
    assert counted == {'+':plus,'*':times}
    print(label,len(rows),'filas,',plus,'sumas,',times,'productos')
print('Incógnitas positivas',len(positive_first),'+',len(positive_last),'=',len(positive_first+positive_last))
print('Intersección de incógnitas entre bloques',sorted(used(before)&used(after)))
print('Los dos operandos y el resultado de cada fila coinciden con la tabla.')
