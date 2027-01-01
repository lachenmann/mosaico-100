"""Cotejo de la semántica y de la imagen para todas las secciones."""
import os, sys, subprocess
from pathlib import Path
def comprobar(out,exe):
    out=Path(out).resolve()
    root=Path(__file__).resolve().parent
    env=dict(os.environ,LEAN_PATH=str(out),ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
    assert (out/'Resultado27.olean').is_file()
    for n,num in [('Especificacion28',5),('Unicidad28',7),('Cierre28',5)]:
        r=subprocess.run([exe,'-j1','--root=.','-o',str(out/(n+'.olean')),n+'.lean'],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        print(r.stdout,flush=True)
        assert r.returncode==0,n
        assert all('depends on axioms:' in x and 'sorryAx' not in x and set(x.split('[')[-1].rstrip(']').split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in r.stdout.splitlines() if x.strip())
        assert r.stdout.count('depends on axioms:')==num,n
        (out/(n+'.log')).write_text(r.stdout,encoding='utf8')
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Ejecutar sin -O")
    comprobar(sys.argv[1],os.getenv('LEAN_EXE','lean'))
