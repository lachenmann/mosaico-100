"""Check conserved mathematical content; does not execute Lean or certify prose."""
from pathlib import Path
from collections import Counter
import argparse,hashlib,json,re
p=argparse.ArgumentParser();p.add_argument('--spanish-root',type=Path);args=p.parse_args()
r=Path(__file__).resolve().parent
esroot=args.spanish_root or (r/'../../es/v0.4').resolve()
names=['S1-SIMULACION-Y-MOSAICOS.md','S2-PELL-Y-COEFICIENTES.md','S3-PUENTE-EFECTIVO.md','S4-ROM.md','S5-COMPILADOR-DE-CINTA.md','S6-MAPA-DE-DEMOSTRACION.md']
pairs=[('main',esroot/'MOSAICO-100-MANUSCRITO-v0.4.md',r/'MOSAICO-100-MANUSCRIPT-en-v0.2.md')]+[(n[:2],esroot/'apendices'/n,r/'apendices'/n) for n in names]
def norm(s):
 s=re.sub(r'\s+','',s)
 for a,b in [(r'\text{enlosdemáscasos}',r'\text{otherwise}'),(r'\text{impar}',r'\text{odd}'),(r'\text{par}',r'\text{even}')]:s=s.replace(a,b)
 return s
def math(t):return [norm(m) for m in re.findall(r'\$\$.*?\$\$|(?<!\$)\$(?!\$).*?(?<!\$)\$(?!\$)',t,re.S)]
def display(t):return [norm(m) for m in re.findall(r'\$\$(.*?)\$\$',t,re.S)]
def code(t):return Counter(re.findall(r'(?<!`)`([^`\n]+)`(?!`)',t))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
checks=[]
for label,es,en in pairs:
 a,b=es.read_text(),en.read_text()
 ok={'math_expressions_same_multiset':Counter(math(a))==Counter(math(b)),
     'display_formulas_same_order':display(a)==display(b),
     'original_code_spans_retained':not(code(a)-code(b)),
     'hash_occurrences_retained':Counter(re.findall(r'\b[0-9a-f]{64}\b',a))==Counter(re.findall(r'\b[0-9a-f]{64}\b',b)),
     'no_replacement_characters':'\ufffd' not in b}
 if label=='main':
  for prefix in ['E','P','A']:
   rows=lambda t:[x.replace('Sólo hojas','Leaves only') for x in t.splitlines() if re.match(r'\| '+prefix+r'\d{2,3} \|',x)]
   ok[prefix+'_rows_unchanged']=rows(a)==rows(b)
 if label=='S4':
  rows=lambda t:[x for x in t.splitlines() if re.match(r'\| \d+ \|',x)]
  ok['ROM_226_rows_unchanged']=rows(a)==rows(b) and len(rows(b))==226
 if label=='S5':ok['command_block_unchanged']=re.findall(r'~~~.*?~~~',a,re.S)==re.findall(r'~~~.*?~~~',b,re.S)
 assert all(ok.values()),(label,ok)
 checks.append({'document':label,'source_sha256':sha(es),'english_sha256':sha(en),'math_expressions':len(math(b)),'display_formulas':len(display(b)),'checks':ok})
# Local English links must exist. Paths into the sealed Spanish tree are separate dependencies.
links=[]
for _,_,en in pairs:
 for target in re.findall(r'\]\(([^)]+)\)',en.read_text()):
  if re.match(r'\w+://',target) or target.startswith('#'):continue
  if '/es/v0.4/' in target:links.append({'from':en.name,'target':target,'kind':'spanish_reference_dependency'});continue
  assert (en.parent/target).resolve().is_file(),(en,target)
  links.append({'from':en.name,'target':target,'kind':'english_link_verified'})
result={'status':'passed','date':'2026-11-28','scope':'Bilingual textual conservation checks. No Lean execution; no independent mathematical review.','normalization':'Math whitespace and the translations of otherwise/odd/even inside text commands. Inline expression order may follow English grammar. ROM labels and the variable name pila remain literal.','documents':checks,'math_expressions_total':sum(x['math_expressions'] for x in checks),'math_expressions_supplements':sum(x['math_expressions'] for x in checks if x['document']!='main'),'links':links}
(r/'TRANSLATION-CHECKS.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':'passed','documents':len(checks),'math_expressions_total':result['math_expressions_total'],'math_expressions_supplements':result['math_expressions_supplements'],'english_links_checked':sum(x['kind']=='english_link_verified' for x in links),'spanish_reference_dependencies':sum(x['kind']=='spanish_reference_dependency' for x in links)},indent=2))
