"""Ensayos de detección de alteraciones sin ejecutar Lean."""
import json,os,tempfile
from pathlib import Path
from validar_replica import validar,axiomas,sha,MODULES

def run():
 with tempfile.TemporaryDirectory(prefix='h100-fixture-') as tmp:
  root=Path(tmp);cold=root/'replica';base=cold/'objetos';out=root/'adicionales';src=root/'fuentes'
  for p in [base,out,src]:p.mkdir(parents=True)
  version='Lean (version 4.36.0, fixture de prueba sin Lean)'
  core=[]
  for i in range(207):
   n='M'+str(i);s=src/(n+'.lean');o=base/(n+'.olean');s.write_text('fuente de ensayo '+n);o.write_bytes(('objeto de ensayo '+n).encode());core.append({'modulo':n,'salida':0,'diagnostico_prueba_omitida':False,'comando':['fixture',str(s)],'fuente_sha256':sha(s),'objeto_sha256':sha(o)})
  actap=cold/'ACTA.json';acta={'version':version,'ok':207,'no_compilados':[],'registros':core};actap.write_text(json.dumps(acta))
  control=cold/'CONTROL.json';control.write_text(json.dumps({'salida':0,'axiomas_en_clausura':['propext']}))
  rows=[]
  for n in sorted(MODULES):
   s=src/(n+'.lean');o=out/(n+'.olean');s.write_text('fuente adicional '+n);o.write_bytes(n.encode());rows.append({'module':n,'source':s.relative_to(root).as_posix(),'source_sha256':sha(s),'object_sha256':sha(o),'returncode':0})
  receipt=out/'COMPILACION.json';record={'version':version,'complete':True,'modules':rows,'base_record':str(actap),'base_record_sha256':sha(actap),'lean_path':os.pathsep.join([str(out),str(base)])};receipt.write_text(json.dumps(record))
  results=[]
  validar(root,receipt);results.append('replica_sintetica_intacta_aceptada')
  def tamper(path,new,label):
   saved=path.read_bytes();path.write_bytes(new)
   try:
    try:validar(root,receipt)
    except (ValueError,FileNotFoundError):results.append(label);return
    raise AssertionError('Alteración no detectada: '+label)
   finally:path.write_bytes(saved)
  tamper(base/'M0.olean',b'alterado','objeto_nucleo_alterado_rechazado')
  tamper(out/'AMLiteral.olean',b'alterado','objeto_adicional_alterado_rechazado')
  tamper(src/'M0.lean',b'alterado','fuente_nucleo_alterada_rechazada')
  tamper(src/'AMLiteral.lean',b'alterado','fuente_adicional_alterada_rechazada')
  tamper(control,json.dumps({'salida':0,'axiomas_en_clausura':['sorryAx']}).encode(),'axioma_no_permitido_rechazado')
  altered=dict(record,version='Lean (version 4.35.0)');tamper(receipt,json.dumps(altered).encode(),'version_incompatible_rechazada')
  log="'RevisorClaude.emision_v1' depends on axioms: [propext, Classical.choice, Quot.sound]\n'RevisorClaude.certificado_v1' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
  axiomas(log);results.append('ambos_terminales_permitidos_aceptados')
  for bad,label in [(log.splitlines()[0],'terminal_ausente_rechazado'),(log.replace('Quot.sound','sorryAx'),'axioma_terminal_no_permitido_rechazado')]:
   try:axiomas(bad)
   except ValueError:results.append(label)
   else:raise AssertionError(label)
  print(json.dumps({'pruebas':len(results),'resultados':results,'Lean_ejecutado':False},ensure_ascii=False,indent=2))
if __name__=='__main__':run()
