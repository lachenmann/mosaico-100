"""Comprueba integridad y enlaces de la entrega editorial; no ejecuta Lean."""
from pathlib import Path
from collections import defaultdict,Counter
import hashlib,json,re,sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parent

def must(ok,msg):
    if not ok:raise ValueError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def residual(op,a,b,c,sign):
    d=defaultdict(int)
    if op=='*':d[tuple(sorted((a,b)))]+=sign(a)*sign(b)
    else:d[(a,)]+=sign(a);d[(b,)]+=(1 if op=='+' else -1)*sign(b)
    d[(c,)]-=sign(c)
    return {k:v for k,v in d.items() if v}

def main():
    man=ROOT/'SHA256SUMS.txt';seen=set()
    for line in man.read_text().splitlines():
        h,n=line.split('  ',1);p=ROOT/n
        must(n not in seen and p.resolve().is_relative_to(ROOT) and p.is_file(),'ruta '+n)
        must(sha(p)==h,'huella '+n);seen.add(n)
    must(seen=={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and p!=man and '__pycache__' not in p.parts},'cobertura manifiesto')
    links=0
    for p in ROOT.rglob('*.md'):
        s=p.read_text();must(r'\(' not in s and r'\[' not in s,'delimitadores Obsidian')
        for label,url in re.findall(r'\[([^\]]+)\]\(([^)]+)\)',s):
            if '://' in url or url.startswith('#'):continue
            q=(p.parent/url.split('#')[0]).resolve();must(q.is_relative_to(ROOT) and q.is_file(),'enlace '+str(p)+' '+url);links+=1
    raw=json.loads((ROOT/'artefactos/combinado-100.json').read_bytes())
    am=json.loads((ROOT/'artefactos/MOSAICO-100-AM.json').read_bytes())
    v1=json.loads((ROOT/'artefactos/MOSAICO-100-AM-v1.json').read_bytes())
    expected={'combinado-100.json':'8e4e27ead6b83a68dcc44157f3b09cdaee86f3fed7d9692c9a046ee08ec84845','MOSAICO-100-AM.json':'e42a0180c381e8583d445768d2868532f71aee34f1d068bbf1192c20750005e5','MOSAICO-100-AM-v1.json':'65bfceac85ba3704e9187156cf7cbe29eb4438b2f579d13bad73451228c2770f'}
    for n,h in expected.items():must(sha(ROOT/'artefactos'/n)==h,'artefacto '+n)
    must(am['k']==145 and len(am['ecuaciones_aritmeticas'])==100 and len(am['comparaciones'])==28,'dimensiones')
    must(raw['constantes']==am['constantes']==v1['constantes'],'constantes comunes')
    count=Counter(x['operacion'] for x in am['ecuaciones_aritmeticas']);must(count=={'+':44,'*':56},'coste')
    paper=(ROOT/'MOSAICO-100-MANUSCRITO-v0.4.md').read_text()
    rows=re.findall(r'^\| (A\d{3}) \| ([+×]) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$',paper,re.M)
    must(len(rows)==100,'tabla AM')
    sign=lambda i:-1 if i in (146,149) else 1
    for i,((op,a,b),r,printed) in enumerate(zip(raw['puertas'],am['ecuaciones_aritmeticas'],rows),59):
        left=residual(op,a,b,i,sign);right=residual(r['operacion'],r['a'],r['b'],r['c'],lambda _:1)
        must(left==right or left=={k:-v for k,v in right.items()},'residuo '+str(i))
        ID,pop,pa,pb,pc,orig=printed
        must(ID==r['id'] and pop==('+' if r['operacion']=='+' else '×') and [int(pa),int(pb),int(pc),int(orig)]==[r['a'],r['b'],r['c'],r['hilo_original']],'tabla impresa')
    must(len(re.findall(r'^\| E\d{2} \|',paper,re.M))==28,'28 ecuaciones impresas')
    must(len(re.findall(r'^\| P\d{3} \|',paper,re.M))==100,'100 puertas impresas')
    must(len(v1['puertas'])==100 and len(v1['igualdades'])==128 and all(0<=a<159 and 0<=b<159 for _,a,b in v1['puertas']),'verificador v1')
    prov=json.loads((ROOT/'PROCEDENCIA-EDITORIAL.json').read_text());must(prov['fuente_zip_sha256']=='3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba','procedencia')
    print(json.dumps({'archivos_verificados':len(seen),'enlaces_locales_verificados':links,'relaciones_AM_impresas':100,'ecuaciones_originales_impresas':28,'puertas_originales_impresas':100,'identidades_residuales':100,'sumas_AM':44,'productos_AM':56,'testigos_AM':145,'igualdades_AM':128,'Lean_ejecutado':False},ensure_ascii=False,indent=2))
if __name__=='__main__':main()
