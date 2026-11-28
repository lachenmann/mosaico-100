"""Integrity and editorial checks; does not execute Lean."""
from pathlib import Path
import hashlib,json,re,subprocess,sys,shutil,tempfile
ROOT=Path(__file__).resolve().parents[1]
def verify(root=ROOT):
    entries=json.loads((root/'provenance/IMPORTED-FILES.json').read_text())['files']
    seen=set()
    for entry in entries:
        name=entry['path'];path=(root/name).resolve()
        if name in seen or not path.is_relative_to(root.resolve()):raise ValueError(name)
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest()!=entry['sha256']:
            raise ValueError('Archivo importado ausente o alterado: '+name)
        seen.add(name)
    snap=root/'scientific/H100-3/agentes/E/nucleo-validado'
    m=json.loads((snap/'MANIFIESTO.json').read_bytes())
    if m['modulos']!=207 or len(m['fuentes'])!=207:raise ValueError('Plan del núcleo')
    for row in m['fuentes']:
        if hashlib.sha256((snap/'fuentes'/(row['modulo']+'.lean')).read_bytes()).hexdigest()!=row['fuente_sha256']:raise ValueError(row['modulo'])
    for row in m['fixtures']:
        if hashlib.sha256((snap/'raiz'/row['ruta']).read_bytes()).hexdigest()!=row['sha256']:raise ValueError(row['ruta'])
    print(json.dumps({'imported_files_verified':len(seen),'core_sources':207,'core_inputs':len(m['fixtures']),'Lean_executed':False}),flush=True)
    return len(seen)
def main():
    verify()
    with tempfile.TemporaryDirectory(prefix='mosaico-check-') as directory:
        copy=Path(directory)
        for name in ['es','en']:shutil.copytree(ROOT/name,copy/name)
        for cmd in ([sys.executable,'-X','utf8','-B',str(copy/'es/v0.4/verificar_manuscrito.py')],
                    [sys.executable,'-X','utf8','-B',str(copy/'en/v0.2/check_translation.py')]):
            subprocess.run(cmd,cwd=copy/'es/v0.4',check=True)
    verify()
if __name__=='__main__':main()
