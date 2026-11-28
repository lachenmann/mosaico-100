"""Réplica fría207 desde snapshotE, sin usar ningún olean del proyecto preexistente.
Uso: python -X utf8 -B H100-3/agentes/E/replicar_nucleo_frio.py [--trabajos 3] [--out H100-3/agentes/E/ruta-nueva]
Sólo escribe E. Crea carpeta nueva en cada llamada. No se ejecuta al importar.
"""
import pathlib,sys,os,json,hashlib,subprocess,time,argparse,datetime,concurrent.futures
ROOT=pathlib.Path(__file__).resolve().parents[3];E=pathlib.Path(__file__).parent;SNAP=E/'nucleo-validado'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('--trabajos',type=int,default=3);p.add_argument('--out',help='Ruta nueva dentro de E; sin sobrescribir. Relativas a la raíz del proyecto.');args=p.parse_args();assert 1<=args.trabajos<=6
 assert sha(SNAP/'MANIFIESTO.json')=='037f2c3079031e2620a5079a2d9a48bd9bdcadde1a1801097c7b9e9a8b5b0cd2'
 assert sha(E/'ControlNucleoE.lean')=='a80257c54cf8d029f0e64798ff5b14c5b078013500b87a42da2b31b3b110cc28'
 m=json.loads((SNAP/'MANIFIESTO.json').read_bytes());assert m['modulos']==207
 lean=pathlib.Path(os.environ.get('LEAN_EXE','C:/Users/alevi/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'))
 version=subprocess.check_output([str(lean),'--version'],text=True).strip();assert '4.36.0' in version
 stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
 if args.out:
  candidate=pathlib.Path(args.out)
  OUT=(candidate if candidate.is_absolute() else ROOT/candidate).resolve()
  assert OUT.is_relative_to(E.resolve()),'La salida debe estar dentro de E'
 else:OUT=E/('replica-nucleo-frio-'+stamp)
 assert not OUT.exists(),'La salida debe ser nueva; nunca se sobrescribe'
 OUT.mkdir(parents=True);LIB=OUT/'objetos';LIB.mkdir();LOG=OUT/'registros';LOG.mkdir()
 env={**os.environ,'LEAN_PATH':str(LIB)}
 by={r['modulo']:r for r in m['fuentes']};assert len(by)==207
 for name,r in by.items():assert sha(SNAP/'fuentes'/(name+'.lean'))==r['fuente_sha256']
 def check_fixtures():
  for r in m['fixtures']:assert sha(SNAP/'raiz'/r['ruta'])==r['sha256'],r['ruta']
 check_fixtures();remaining=set(by);done=set();active={};records=[];failed=False
 def compile_one(name):
  r=by[name];src=SNAP/'fuentes'/(name+'.lean');deps={d:sha(LIB/(d+'.olean')) for d in r['imports']}
  cmd=[str(lean),'-j','1','--root='+str(SNAP/'fuentes'),'-o',str(LIB/(name+'.olean')),str(src)]
  start=time.time()
  with (LOG/(name+'.log')).open('wb') as f:proc=subprocess.run(cmd,cwd=SNAP/'raiz',env=env,stdout=f,stderr=subprocess.STDOUT)
  assert sha(src)==r['fuente_sha256']
  for dep,h in deps.items():assert sha(LIB/(dep+'.olean'))==h
  text=(LOG/(name+'.log')).read_text(encoding='utf-8',errors='replace')
  return {'modulo':name,'fuente_sha256':sha(src),'dependencias_objetos':deps,'salida':proc.returncode,'segundos':time.time()-start,'comando':cmd,'objeto_sha256':sha(LIB/(name+'.olean')) if proc.returncode==0 else None,'log_sha256':sha(LOG/(name+'.log')),'diagnostico_prueba_omitida':'sorryAx' in text}
 with concurrent.futures.ThreadPoolExecutor(max_workers=args.trabajos) as pool:
  while remaining or active:
   if not failed:
    ready=sorted(n for n in remaining if set(by[n]['imports'])<=done)
    for name in ready[:max(0,args.trabajos-len(active))]:remaining.remove(name);active[pool.submit(compile_one,name)]=name
   if not active:
    if remaining and not failed:raise RuntimeError(('Ciclo o dependencia ausente',sorted(remaining)))
    break
   finished,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
   for fut in finished:
    name=active.pop(fut);r=fut.result();records.append(r)
    if r['salida']==0 and not r['diagnostico_prueba_omitida']:done.add(name)
    else:failed=True
    check_fixtures()
    act={'version':version,'tipo':'Réplica fría de207 fuentes físicos del núcleo, sinolean proyecto previos','LEAN_PATH':str(LIB),'registros':records,'ok':len(done),'no_compilados':sorted(remaining),'fuentes_plan_sha256':sha(SNAP/'MANIFIESTO.json'),'fixtures':m['fixtures']}
    (OUT/'ACTA.json').write_text(json.dumps(act,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(name,r['salida'],round(r['segundos'],2),flush=True)
 check_fixtures()
 for n,r in by.items():assert sha(SNAP/'fuentes'/(n+'.lean'))==r['fuente_sha256']
 print('SALIDA',OUT,'OK',len(done),'DE207',flush=True)
 if failed or len(done)!=207:sys.exit(1)
 # Control tipado e inventario nuevos sobre los207 objetos recién compilados.
 control=E/'ControlNucleoE.lean';control_sha=sha(control)
 control_env={**env,'H100_INVENTARIO':str(OUT/'DECLARACIONES-CONTROL.json')}
 cmd=[str(lean),'-j','1','--root='+str(E),'-o',str(LIB/'ControlNucleoE.olean'),str(control)]
 start=time.time()
 with (LOG/'ControlNucleoE.log').open('wb') as f:r=subprocess.run(cmd,cwd=SNAP/'raiz',env=control_env,stdout=f,stderr=subprocess.STDOUT)
 receipt={'salida':r.returncode,'comando':cmd,'segundos':time.time()-start,'fuente_sha256':control_sha,'fuente_estable':sha(control)==control_sha,'log_sha256':sha(LOG/'ControlNucleoE.log')}
 if r.returncode==0:
  declarations=json.loads((OUT/'DECLARACIONES-CONTROL.json').read_bytes())
  receipt['axiomas_en_clausura']=[n for n,d in declarations.items() if d['clase']=='axiom']
 (OUT/'CONTROL.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 assert r.returncode==0 and receipt['fuente_estable']
 assert set(receipt['axiomas_en_clausura'])=={'propext','Classical.choice','Quot.sound'}
 check_fixtures()
if __name__=='__main__':main()
