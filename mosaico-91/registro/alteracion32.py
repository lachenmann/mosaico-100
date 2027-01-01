"""Ejecutar sobre una copia descomprimida del paquete de prepublicación y sus objetos compilados."""
import argparse, tempfile, subprocess, sys, os
from pathlib import Path
if not __debug__: raise RuntimeError("Ejecutar sin optimización")
p=argparse.ArgumentParser()
p.add_argument('paquete',type=Path)
p.add_argument('objetos',type=Path)
a=p.parse_args()
package=a.paquete.resolve()
out=a.objetos.resolve()
assert (out/'Verificador29.olean').is_file()
exe=os.environ.get('LEAN_EXE','lean')
env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0',LEAN_PATH=str(out))
original=package/'Certificado91/Apendice32.lean'
generator=package/'Revision/generarControl32.py'
source=(package/'Manuscrito/Sistema91.md').read_text(encoding='utf-8-sig')
first=r'| E003 | $e\cdot y_{41}=y_{43}$ |'
assert source.count(first)==1
corrupt=source.replace(first,first.replace(r'e\cdot',r'p\cdot'))
assert source.count(r'\cdot')==corrupt.count(r'\cdot')==53
with tempfile.TemporaryDirectory() as f:
 d=Path(f)
 s=d/'Sistema91.md'
 alt=d/'Apendice32.lean'
 def run(cmd):
  return subprocess.run(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
 pre=[sys.executable,'-X','utf8','-B',str(generator),str(s)]
 s.write_text(source,encoding='utf8')
 assert run(pre+[str(original),'--check']).returncode==0
 print('La tabla original coincide.')
 s.write_text(corrupt,encoding='utf8')
 bad=run(pre+[str(original),'--check'])
 assert bad.returncode!=0
 print('El cotejo detectó que E003 usa p en vez de e.')
 new=run(pre+[str(alt)])
 assert new.returncode==0,new.stdout
 v=run([exe,'-j1','--root=.',alt.name])
 assert v.returncode!=0 and 'rfl' in v.stdout and 'error' in v.stdout,v.stdout[:350]
 print('La igualdad por definición de la tabla alterada falla en Lean.')
 pos=v.stdout.index('error')
 print(v.stdout[max(0,pos-26):pos+320])
