"""Controles de trazabilidad de una réplica local; no ejecuta Lean."""
from pathlib import Path
import hashlib,json,os,re
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES={'Puente24','ExtremoA','AMAlgebra','AMSignos','AMIndice','AMCertificado','AMLiteral','AMVerificadorV1','PuenteAM','Control3'}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def require(ok,message):
 if not ok:raise ValueError(message)
def version(v):return bool(re.search(r'version 4\.36\.0(?:[,\s])',v))
def validar(root,receipt):
 root=Path(root).resolve();receipt=Path(receipt).resolve()
 require(receipt.is_relative_to(root),'Recibo fuera de la extracción')
 record=json.loads(receipt.read_text(encoding='utf8'))
 require(version(record.get('version','')),'Versión del recibo')
 rows=record.get('modules',[])
 require(record.get('complete') and len(rows)==10 and {x['module'] for x in rows}==MODULES,'Diez módulos esperados')
 require(all(x['returncode']==0 for x in rows),'Salida de adicionales')
 actap=Path(record['base_record']).resolve()
 require(actap.is_relative_to(root) and sha(actap)==record['base_record_sha256'],'Hash del acta base')
 acta=json.loads(actap.read_text(encoding='utf8'));core=acta.get('registros',[])
 require(version(acta.get('version','')),'Versión del núcleo')
 require(acta.get('ok')==207 and not acta.get('no_compilados') and len(core)==207 and len({x['modulo'] for x in core})==207,'Núcleo incompleto')
 base=actap.parent/'objetos'
 expected=[receipt.parent.resolve(),base.resolve()]
 paths=[Path(x).resolve() for x in record['lean_path'].split(os.pathsep)]
 require(paths==expected and all(x.is_dir() for x in paths),'LEAN_PATH no corresponde a la réplica')
 for x in core:
  require(x['salida']==0 and not x.get('diagnostico_prueba_omitida',True),'Prueba omitida o compilación fallida')
  source=Path(x['comando'][-1]).resolve()
  require(source.is_relative_to(root) and sha(source)==x['fuente_sha256'],'Fuente de núcleo '+x['modulo'])
  require(sha(base/(x['modulo']+'.olean'))==x['objeto_sha256'],'Objeto de núcleo '+x['modulo'])
 control=json.loads((actap.parent/'CONTROL.json').read_text(encoding='utf8'))
 require(control.get('salida')==0 and 'axiomas_en_clausura' in control,'Control ausente o fallido')
 require(set(control['axiomas_en_clausura'])<=ALLOWED,'Axiomas del control')
 for x in rows:
  source=(root/x['source']).resolve()
  require(source.is_relative_to(root) and sha(source)==x['source_sha256'],'Fuente adicional '+x['module'])
  require(sha(receipt.parent/(x['module']+'.olean'))==x['object_sha256'],'Objeto adicional '+x['module'])
 return record['lean_path']
def axiomas(text):
 result={}
 for name in ['RevisorClaude.emision_v1','RevisorClaude.certificado_v1']:
  matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",text)
  require(len(matches)==1,'Impresión de axiomas ausente o duplicada: '+name)
  values={v.strip() for v in matches[0].split(',') if v.strip()}
  require(values<=ALLOWED,'Axiomas no permitidos: '+name)
  result[name]=sorted(values)
 return result
