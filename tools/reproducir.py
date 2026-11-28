"""Build the imported 207+10+AM-v1 sources in new libraries; never installs Lean."""
from pathlib import Path
import argparse,datetime,json,os,re,runpy,shutil,subprocess,sys
from verificar_repo import verify,ROOT
ALLOWED={'propext','Classical.choice','Quot.sound'}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',help='Path to an installed Lean 4.36.0 executable')
    p.add_argument('--trabajos',type=int,choices=range(1,7),default=1)
    p.add_argument('--out',type=Path,help='New output directory; must not exist')
    args=p.parse_args();verify()
    selected=args.lean or os.environ.get('LEAN_EXE') or shutil.which('lean')
    if not selected:raise SystemExit('Indique --lean con Lean 4.36.0 ya instalado')
    lean=Path(selected).expanduser().resolve()
    version=subprocess.check_output([str(lean),'--version'],text=True).strip()
    if not re.search(r'version 4\.36\.0(?:[,\s])',version):raise SystemExit('Versión incompatible: '+version)
    stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    out=(args.out or ROOT/'build'/stamp).resolve()
    if out.exists():raise SystemExit('La salida debe ser nueva: '+str(out))
    out.mkdir(parents=True);science=out/'scientific'
    shutil.copytree(ROOT/'scientific',science)
    # Additional modules read their literal JSON inputs from the scientific root.
    shutil.copytree(science/'H100-3/agentes/E/nucleo-validado/raiz',science,dirs_exist_ok=True)
    e=science/'H100-3/agentes/E';cold=e/('replica-repo-'+stamp)
    env=dict(os.environ,LEAN_EXE=str(lean))
    subprocess.run([sys.executable,'-X','utf8','-B',str(e/'replicar_nucleo_frio.py'),
                    '--out',str(cold),'--trabajos',str(args.trabajos)],cwd=science,env=env,check=True)
    extra=science/'H100-3/formalizacion-lean/replicas'/('repo-'+stamp)
    script=science/'H100-3/herramientas/reproducir_adicionales.py'
    entry=runpy.run_path(str(script))['main'];entry.__globals__['EXE']=lean
    before=Path.cwd();oldargv=sys.argv[:]
    try:
        os.chdir(science)
        sys.argv=[str(script),'--base',str(cold/'objetos'),'--out',str(extra)]
        if entry()!=0:raise RuntimeError('Compilación adicional incompleta')
    finally:os.chdir(before);sys.argv=oldargv
    supp=out/'supplement';supp.mkdir()
    src=supp/'ComposicionV1Claude.lean'
    shutil.copyfile(ROOT/'es/v0.4/certificados/ComposicionV1Claude.lean',src)
    obj=supp/'ComposicionV1Claude.olean'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(extra),str(cold/'objetos')]))
    cmd=[str(lean),'-j','1','--root='+str(supp),'-o',str(obj),str(src)]
    proc=subprocess.run(cmd,cwd=science,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (supp/'Lean.log').write_bytes(proc.stdout)
    log=proc.stdout.decode('utf8',errors='replace');print(log,end='')
    if proc.returncode or not obj.is_file():raise RuntimeError('Fallo en suplemento AM-v1')
    axioms={}
    for terminal in ['RevisorClaude.emision_v1','RevisorClaude.certificado_v1']:
        found=re.search("'"+re.escape(terminal)+r"'\s+depends on axioms:\s*\[([^\]]*)\]",log)
        if not found:raise RuntimeError('Terminal ausente: '+terminal)
        values={x.strip() for x in found[1].split(',') if x.strip()}
        if not values<=ALLOWED:raise RuntimeError('Axiomas no permitidos: '+terminal)
        axioms[terminal]=sorted(values)
    receipt={'lean':version,'core_receipt':str(cold/'ACTA.json'),'additional_receipt':str(extra/'COMPILACION.json'),
             'supplement_exit_code':proc.returncode,'axioms':axioms,'scope':'207 core modules, 10 additional modules and external AM-v1 supplement'}
    (out/'RESULTADO.json').write_text(json.dumps(receipt,indent=2)+'\n')
    verify();print('RECOMPILACIÓN COMPLETADA:',out)
if __name__=='__main__':main()
