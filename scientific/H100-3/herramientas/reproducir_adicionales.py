"""Compilación en biblioteca nueva, sin cachés de los agentes.

Requiere una réplica integral de la base. No modifica informes, fuentes ni logs sellados.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

ROOT=Path(__file__).resolve().parents[2]
EXE=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--base',default='H100-3/formalizacion-lean/base')
    p.add_argument('--out',required=True)
    p.add_argument('--solo',nargs='*')
    args=p.parse_args()
    base=(ROOT/args.base).resolve()
    out=(ROOT/args.out).resolve()
    assert out.is_relative_to(ROOT/'H100-3')
    assert not out.exists() or not any(out.iterdir()),'Use una carpeta de salida nueva y vacía'
    out.mkdir(parents=True,exist_ok=True)
    manifest=base.parent/'MANIFIESTO.json'
    cold_record=base.parent/'ACTA.json'
    if manifest.exists():
        state=json.loads(manifest.read_bytes())
        assert state['modulos']==207
        for r in state['fuentes']:
            assert sha(base/(r['modulo']+'.olean'))==r['objeto_sha256']
            assert sha(base.parent/'fuentes'/(r['modulo']+'.lean'))==r['fuente_sha256']
        record_source=manifest
    elif cold_record.exists():
        state=json.loads(cold_record.read_bytes())
        assert state['ok']==207 and not state['no_compilados']
        for r in state['registros']:
            assert r['salida']==0 and not r['diagnostico_prueba_omitida']
            assert sha(base/(r['modulo']+'.olean'))==r['objeto_sha256']
            assert sha(Path(r['comando'][-1]))==r['fuente_sha256']
        control=json.loads((base.parent/'CONTROL.json').read_bytes())
        assert control['salida']==0
        record_source=cold_record
    else:
        record_source=base/'RECOMPILACION.json'
        state=json.loads(record_source.read_bytes())
        assert len(state['ok'])==300 and not state['failed'] and not state['blocked']
        for n,r in state['ok'].items():
            assert sha(base/(n+'.olean'))==r['object_sha256']
            assert sha(ROOT/r['source'])==r['source_sha256']
    jobs=[('Puente24','H100-2.4/auditores/D/Puente24.lean'),
          ('ExtremoA','H100-3/agentes/A/formalizacion-lean/ExtremoA.lean'),
          *[(n,'H100-3/agentes/B/'+n+'.lean') for n in
            ['AMAlgebra','AMSignos','AMIndice','AMCertificado','AMLiteral']],
          ('AMVerificadorV1','H100-3/agentes/E/AMVerificadorV1.lean'),
          ('PuenteAM','H100-3/agentes/A/formalizacion-lean/PuenteAM.lean'),
          ('Control3','H100-3/formalizacion-lean/Control3.lean')]
    if args.solo:
        jobs=[(n,s) for n,s in jobs if n in args.solo]
        assert len(jobs)==len(args.solo),'Módulo desconocido'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(base)]))
    records=[]
    version=subprocess.check_output([str(EXE),'--version'],text=True).strip()
    for n,s in jobs:
        source=ROOT/s
        original=sha(source)
        content=source.read_text(encoding='utf8')
        assert not re.search(r'\b(sorry|sorryAx|admit|native_decide)\b|^\s*axiom\s',content,re.M),n
        cmd=[str(EXE),'-j','1','--root='+str(source.parent),'-o',str(out/(n+'.olean')),str(source)]
        start=time.monotonic()
        proc=subprocess.run(cmd,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(n+'.log')).write_bytes(proc.stdout)
        log=proc.stdout.decode('utf8',errors='replace')
        axiom_lists=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
        axioms=sorted({a.strip() for row in axiom_lists for a in row.split(',') if a.strip()})
        records.append(dict(module=n,source=s,source_sha256=original,returncode=proc.returncode,
            command=cmd,seconds=round(time.monotonic()-start,3),axioms_printed=axioms,
            object_sha256=sha(out/(n+'.olean')) if proc.returncode==0 else None))
        record=dict(version=version,lean_path=env['LEAN_PATH'],base_record=str(record_source),base_record_sha256=sha(record_source),
                    modules=records,complete=len(records)==len(jobs) and all(r['returncode']==0 for r in records))
        (out/'COMPILACION.json').write_text(json.dumps(record,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
        assert sha(source)==original,n
        print(n,proc.returncode,records[-1]['seconds'],flush=True)
        assert proc.returncode==0,log[-10000:]
        assert set(axioms)<={'propext','Classical.choice','Quot.sound'},axioms
    return 0

if __name__=='__main__':
    raise SystemExit(main())
