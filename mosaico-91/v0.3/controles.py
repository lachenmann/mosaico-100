"""Ejecuta controles de fila, revisión polinómica y controles finitos. Python 3.10+."""
from pathlib import Path
import hashlib,sys,subprocess
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Ejecutar sin -O")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def leer(p):return p.read_text(encoding='utf-8-sig').strip()
def main():
    if (root/'SHA256SUMS').exists():
        for linea in leer(root/'SHA256SUMS').splitlines():
            digest,rel=linea.split('  ',1)
            assert sha(root/rel)==digest,rel
        print("Integridad del inventario confirmada.",flush=True)
    for src,extra in [
      ('Revision/audita28.py',['Certificado91']),('Revision/negativos28.py',[]),
      ('Certificado91/Mosaico/controlCoste27.py',[]),('Certificado91/Mosaico/controlFilas27.py',[]),
      ('Revision/mutaciones29.py',[]),('Revision/generarControl32.py',['Manuscrito/MOSAICO-91-Manuscrito-v03.md','Certificado91/Apendice32.lean','--check']),('Suplemento/compara_am100.py',[])]:
        p=root/src
        r=subprocess.run([sys.executable,'-X','utf8','-B',str(p)]+extra,cwd=root,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode:raise RuntimeError((src,r.stdout[-600:]))
        if p.with_suffix('.txt').exists():assert r.stdout.strip()==leer(p.with_suffix('.txt')),(src,r.stdout[-300:])
        print("OK",src,flush=True)
    cotejar(root)
    print("Controles completos. Las pruebas de Lean y la inspección de los PDF se ejecutan aparte.")

def cotejar(root):
    import re,csv
    a=leer(root/'Certificado91/Referencias/Sistema91.md')
    b=leer(root/'Manuscrito/MOSAICO-91-Manuscrito-v03.md')
    t=leer(root/'Manuscrito/MOSAICO-91-Manuscrito-v03-AMS.tex')
    m=leer(root/'Manuscrito/Sistema91.md')
    s=leer(root/'Suplemento/Concordancia91.md')
    src=leer(root/'Certificado91/Edicion29.lean')
    lines=re.findall(r'⟨(\d+),(\d+),⟨(true|false),(\d+),(\d+),(\d+)⟩⟩',src)
    pat=r'\| (E\d+) \| \$(.+?)\$ \|'
    previa=re.findall(pat.replace('E','A'),a)
    nueva=re.findall(pat,b)
    ant=list(range(1,3))+list(range(4,93))
    assert [r for r,_ in previa]==['A%03d'%j for j in ant]
    assert nueva==[('E%03d'%i,q) for i,(_,q) in enumerate(previa,1)]
    assert nueva==re.findall(pat,m)==sorted(re.findall(r'(E\d+) & \$(.+?)\$ ',t))
    assert t.count('{')==t.count('}') and t.count('$')%2==0
    assert not re.search(r'A\d{3}',t+b+leer(root/'Manuscrito/texto.txt'))
    assert re.findall(r'\| (E\d+) \| (A\d+) \| (\d+) \| \$(.+?)\$ \|',s)==[(z,previa[k][0],str(k),q) for k,(z,q) in enumerate(nueva)]
    with (root/'Suplemento/Concordancia91.csv').open(encoding='utf-8-sig',newline='') as f: data=list(csv.DictReader(f))
    assert len(data)==len(lines)==91
    pos={'e':0,'p':1,'1':106,'2':107,'3':108,'4':109,r'\Theta':110,'K':111,'U':112,'E':113,'S':114}
    pos.update({'y_{%d}'%i:i-(i>42) for i in range(2,107) if i!=42})
    seen=[set(),set()]
    for i,((z,q),r,dr) in enumerate(zip(nueva,data,lines)):
        op='+' if '+' in q else r'\cdot '
        x,y,w=(r[k] for k in ('operando_1','operando_2','resultado'))
        assert (r['id_v02'],r['id_v01'],r['indice_Lean'],r['ecuacion_latex'])==(z,previa[i][0],str(i),q)
        assert r['bloque']==('prefijo' if i<33 else 'terminal')
        assert r['operacion']==('suma' if op=='+' else 'producto')
        assert x+op+y+'='+w==q
        assert dr==(str(i+1),str(ant[i]),str(op=='+').lower(),str(pos[x]),str(pos[y]),str(pos[w]))
        seen[int(i>=33)].update([x,y,w])
    assert len(seen[0]|seen[1])==115
    assert {k for k in seen[0]&seen[1] if k.startswith('y_')}=={'y_{4}','y_{58}','y_{65}'}
    assert [sum('+' in q for _,q in sl) for sl in (nueva[:33],nueva[33:])]==[16,22]
    print("OK 91 filas en Lean, TeX, CSV y las tres tablas Markdown. Coincidencia íntegra con v0.1.")
if __name__=='__main__':main()
