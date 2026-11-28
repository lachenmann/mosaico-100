"""Reproduce el suplemento AM-v1 usando una réplica científica Lean 4.36.0."""
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,sys
from pathlib import Path

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--proyecto',required=True,type=Path,help='Extracción completa de H100-3')
 p.add_argument('--lean',required=True,help='Ejecutable Lean 4.36.0')
 p.add_argument('--salida',required=True,type=Path,help='Directorio nuevo fuera de las entregas selladas')
 g=p.add_mutually_exclusive_group(required=True)
 g.add_argument('--recompilar',action='store_true',help='Ejecuta primero la receta fría completa con un trabajador')
 g.add_argument('--recibo',type=Path,help='COMPILACION.json de una réplica completa existente, en esta máquina')
 a=p.parse_args();root=a.proyecto.expanduser().resolve();out=a.salida.expanduser().resolve()
 here=Path(__file__).resolve().parent;source=here.parent/'certificados/ComposicionV1Claude.lean'
 if out.is_relative_to(root) or out.is_relative_to(here.parent):raise ValueError('La salida debe quedar fuera de ambas entregas')
 if out.exists():raise FileExistsError('Use un directorio de salida nuevo')
 exe=Path(shutil.which(a.lean) or a.lean).expanduser().resolve()
 version=subprocess.check_output([str(exe),'--version'],text=True).strip()
 if not re.search(r'version 4\.36\.0(?:[,\s])',version):raise ValueError(version)
 expected={
 'H100-3/agentes/B/MOSAICO-100-AM.json':'e42a0180c381e8583d445768d2868532f71aee34f1d068bbf1192c20750005e5',
 'H100-3/agentes/E/MOSAICO-100-AM-v1.json':'65bfceac85ba3704e9187156cf7cbe29eb4438b2f579d13bad73451228c2770f'}
 for n,h in expected.items():
  if sha(root/n)!=h:raise ValueError('JSON alterado: '+n)
 if sha(source)!='cff8fbbba949450f530c85511a552c998f4a124f9a29e1845e7032a2afc08fb1':raise ValueError('Fuente del suplemento alterada')
 recipe=root/'H100-3-EMPAQUETADO/REPRODUCIR-PAQUETE.py'
 replicas=root/'H100-3/formalizacion-lean/replicas'
 previous=set(replicas.glob('paquete-*/COMPILACION.json'))
 cmd=[sys.executable,'-X','utf8','-B',str(recipe)]
 if a.recompilar:cmd+=['--recompilar','--lean',str(exe),'--trabajos','1']
 subprocess.run(cmd,cwd=root,check=True)
 if a.recompilar:
  new=set(replicas.glob('paquete-*/COMPILACION.json'))-previous
  if len(new)!=1:raise ValueError('No se identificó un único recibo nuevo')
  receipt=new.pop()
 else:receipt=a.recibo.expanduser().resolve()
 record=json.loads(receipt.read_text(encoding='utf8'))
 if not record.get('complete') or len(record.get('modules',[]))!=10 or any(x['returncode']!=0 for x in record['modules']):raise ValueError('Recibo adicional incompleto')
 actap=Path(record['base_record'])
 if sha(actap)!=record['base_record_sha256']:raise ValueError('Hash del acta base')
 acta=json.loads(actap.read_text(encoding='utf8'))
 if acta.get('ok')!=207 or len(acta.get('registros',[]))!=207 or any(x['salida']!=0 for x in acta['registros']):raise ValueError('Réplica de núcleo incompleta')
 # These paths intentionally come from the new/local compilation receipt, never from Claude's machine.
 paths=record['lean_path'].split(os.pathsep)
 if not paths or any(not Path(x).is_dir() for x in paths):raise ValueError('LEAN_PATH no existe en esta máquina')
 out.mkdir(parents=True)
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
 obj=out/'ComposicionV1Claude.olean';log=out/'ComposicionV1Claude.salida.txt'
 command=[str(exe),'-j','1','--root='+str(source.parent),'-o',str(obj),str(source)]
 with log.open('w',encoding='utf8') as f:r=subprocess.run(command,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,text=True)
 report={'fecha_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean':version,'comando':command,'cwd':str(root),'LEAN_PATH':env['LEAN_PATH'],'salida':r.returncode,'fuente_sha256':sha(source),'objeto_sha256':sha(obj) if obj.exists() else None,'log_sha256':sha(log),'recibo_base':str(receipt),'json_sha256':expected}
 (out/'RESULTADO.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
 print(log.read_text(encoding='utf8'));print('Resultado guardado en',out)
 if r.returncode:raise SystemExit(r.returncode)
if __name__=='__main__':main()
