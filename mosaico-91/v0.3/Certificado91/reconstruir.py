"""Recompilación reproducible del cierre de importaciones del teorema de 91."""
import os, sys, re, subprocess, hashlib, argparse
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
if not __debug__: raise RuntimeError("Ejecutar sin -O")
def sha(b):return hashlib.sha256(b).hexdigest()
def txt(p):return p.read_text(encoding="utf-8-sig")
def archivos(folder):
    for line in txt(folder/'FUENTES.sha256').splitlines():
        h,k=line.split('  ',1)
        assert sha((folder/k).read_bytes())==h,k
def graph(root):
    g={}
    def rec(n):
        if n in g:return
        names=re.findall(r'^\s*import\s+(\w+)\s*$', txt(root/(n+'.lean')), re.M)
        g[n]=[x for x in names if x not in ('Std','Lean','Init')]
        for m in g[n]:rec(m)
    rec('Resultado27')
    assert len(g)==146,len(g)
    return g
def build(folder,o,num,exe):
    root=folder/'lean'
    archivos(folder)
    g=graph(root)
    assert set(x.stem for x in root.glob('*.lean'))==set(g)
    o.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_PATH=str(o.resolve()),ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
    env.pop('LEAN_SRC_PATH',None)
    v=subprocess.check_output([exe,'--version'],cwd=root,env=env,encoding='utf8')
    assert 'version 4.36.0,' in v,v
    print(v.strip(),flush=True)
    def uno(n):
        out=o/(n+'.olean')
        r=subprocess.run([exe,'-j1','--root=.','-o',str(out.resolve()),n+'.lean'],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        assert not r.returncode,(n,r.stdout[:1000])
        assert 'sorryAx' not in r.stdout and "uses 'sorry'" not in r.stdout,n
        log=root/(n+'.log')
        (o/(n+'.log')).write_text(r.stdout,encoding='utf-8')
        if log.exists():assert txt(log).strip()==r.stdout.strip(),n
        if n=='Resultado27':
            assert "'E27.Resultado.cota91' depends on axioms: [propext, Classical.choice, Quot.sound]" in r.stdout
            print(r.stdout,flush=True)
    t=TopologicalSorter(g)
    t.prepare()
    pending={}
    i=0
    with ThreadPoolExecutor(max_workers=num) as pool:
        while t.is_active():
            for n in t.get_ready():pending[pool.submit(uno,n)]=n
            for fut in wait(pending,return_when=FIRST_COMPLETED).done:
                n=pending.pop(fut)
                fut.result()
                t.done(n)
                i+=1
                print(i,n,flush=True)
    archivos(folder)
    assert i==146
    auditar(folder,o)
def auditar(folder,out):
    root=folder/'lean'
    archivos(folder)
    g=graph(root)
    counts={}
    for n in sorted(g):
        assert (out/(n+'.olean')).is_file(),n
        old=root/(n+'.log')
        data=txt(out/(n+'.log'))
        if old.exists():assert txt(old).strip()==data.strip(),n
        assert "sorryAx" not in data and "uses 'sorry'" not in data
        queries=len(re.findall(r'(?m)^\s*#print axioms ',txt(root/(n+'.lean'))))
        outputs=[s for s in data.splitlines() if 'axiom' in s]
        assert len(outputs)==queries,(n,queries,len(outputs))
        for s in outputs:
            if s.endswith("does not depend on any axioms"):key="ninguno"
            else:
                assert "depends on axioms: [" in s and s.endswith("]"),s
                key=s.split("[")[-1].rstrip("]")
                assert set(key.split(", ")) <= {"propext","Classical.choice","Quot.sound"},s
            counts[key]=counts.get(key,0)+1
    assert "'E27.Resultado.cota91' depends on axioms: [propext, Classical.choice, Quot.sound]" in txt(out/'Resultado27.log')
    assert sum(counts.values())==454 and len(g)==146,(len(g),counts)
    print('Cota 91 verificada. Módulos locales',len(g),'consultas',sum(counts.values()),flush=True)
    for k,v in sorted(counts.items()):print(v,k,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--destino',type=Path,required=True)
    p.add_argument('-j',type=int,default=2,choices=range(1,7))
    a=p.parse_args()
    from adicional import comprobar
    build(Path(__file__).resolve().parent,a.destino.resolve(),a.j,os.getenv("LEAN_EXE","lean"))
    comprobar(a.destino,os.getenv("LEAN_EXE","lean"))
    print("Etapa 28. Tres módulos y 17 consultas adicionales verificados.")
