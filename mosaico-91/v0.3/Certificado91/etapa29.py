"""Comprueba el certificado de 151 módulos de MOSAICO-91. Lean 4.36.0."""
from pathlib import Path
import argparse, os, subprocess
from reconstruir import build, auditar
from adicional import comprobar
def main():
    if not __debug__: raise RuntimeError("Ejecutar sin -O")
    p=argparse.ArgumentParser()
    p.add_argument('--destino',type=Path,required=True)
    p.add_argument('-j',type=int,default=2,choices=range(1,7))
    p.add_argument('--base-existente',action='store_true',help='Solo para un directorio creado por reconstruir.py en esta misma versión')
    a=p.parse_args()
    root=Path(__file__).resolve().parent
    out=a.destino.resolve()
    exe=os.getenv('LEAN_EXE','lean')
    env=dict(os.environ,LEAN_PATH=str(out),ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
    v=subprocess.check_output([exe,'--version'],env=env,encoding='utf-8',cwd=root)
    assert 'version 4.36.0,' in v
    if a.base_existente:
        auditar(root,out)
    else:
        build(root,out,a.j,exe)
    comprobar(out,exe)
    for n,num in [('Edicion29',9),('Verificador29',8)]:
        r=subprocess.run([exe,'-j1','--root=.','-o',str(out/(n+'.olean')),n+'.lean'],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        print(r.stdout,flush=True)
        assert r.returncode==0,n
        rows=[s for s in r.stdout.splitlines() if s.strip()]
        assert len(rows)==num
        for s in rows:
            assert s.startswith("'E29.") and ('does not depend on any axioms' in s or ('depends on axioms: [' in s and set(s.split('[')[-1].rstrip(']').split(', ')) <= {'propext','Classical.choice','Quot.sound'})),s
        (out/(n+'.log')).write_text(r.stdout,encoding='utf8')
    print("MOSAICO-91 v0.2. 151 módulos y 488 consultas verificadas.")
if __name__=='__main__':main()
