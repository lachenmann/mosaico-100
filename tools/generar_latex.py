"""Generate editable LaTeX drafts from frozen Spanish/English Markdown (Pandoc required)."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess
ROOT=Path(__file__).resolve().parents[1]
LATEX=ROOT/'latex'
SUPPS=['S1-SIMULACION-Y-MOSAICOS','S2-PELL-Y-COEFICIENTES','S3-PUENTE-EFECTIVO','S4-ROM','S5-COMPILADOR-DE-CINTA','S6-MAPA-DE-DEMOSTRACION']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def math_nodes(node):
    if isinstance(node,dict):
        if node.get('t')=='Math':yield node['c'][1]
        else:
            for value in node.values():yield from math_nodes(value)
    elif isinstance(node,list):
        for value in node:yield from math_nodes(value)
def convert(text,source,namespace,shift=False):
    env=dict(os.environ,MOSAIC_SOURCE_PATH=source.relative_to(ROOT).as_posix(),MOSAIC_NAMESPACE=namespace)
    args=['pandoc','--from=markdown+tex_math_dollars','--to=latex','--wrap=none','--lua-filter='+str(LATEX/'shared/layout.lua')]
    if shift:args+=['--shift-heading-level-by=-1']
    tex=subprocess.check_output(args,input=text,text=True,env=env)
    ast=json.loads(subprocess.check_output(['pandoc','--from=markdown+tex_math_dollars','--to=json'],input=text,text=True))
    values=list(math_nodes(ast))
    rendered=re.findall(r'\\\[(.*?)\\\]|\\\((.*?)\\\)',tex,re.S)
    back=[a if a else b for a,b in rendered]
    if values!=back:raise ValueError('Math changed during conversion: '+str(source))
    return tex,values

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--check',action='store_true');args=p.parse_args()
    outputs={};records=[]
    for lang,folder,name,summary in [('es','es/v0.4','MOSAICO-100-MANUSCRITO-v0.4.md','Resumen'),('en','en/v0.2','MOSAICO-100-MANUSCRIPT-en-v0.2.md','Abstract')]:
        src=ROOT/folder/name;text=src.read_text(encoding='utf-8')
        title=text.splitlines()[0].removeprefix('# ')
        start=text.index('## '+summary);cut=text.index('\n## 1.',start)
        abstract=text[start+len('## '+summary):cut].strip()
        body=text[cut:].strip()
        for filename,part in [('abstract.tex',abstract),('body.tex',body)]:
            tex,values=convert(part,src,'main',True)
            outputs[LATEX/lang/filename]='% Generated from '+src.relative_to(ROOT).as_posix()+'; edit the source or regenerate.\n'+tex
            records.append({'source':src.relative_to(ROOT).as_posix(),'source_sha256':sha(src),'output':f'{lang}/{filename}','math_expressions':len(values),'math_sha256':hashlib.sha256(json.dumps(values,ensure_ascii=False).encode()).hexdigest()})
        for i,supp in enumerate(SUPPS,1):
            source=ROOT/folder/'apendices'/(supp+'.md')
            tex,values=convert(source.read_text(encoding='utf-8'),source,'s'+str(i))
            outputs[LATEX/lang/'supplements'/('S'+str(i)+'.tex')]='% Generated from '+source.relative_to(ROOT).as_posix()+'\n\\clearpage\n\\phantomsection\\label{supp-s'+str(i)+'}\n'+tex
            records.append({'source':source.relative_to(ROOT).as_posix(),'source_sha256':sha(source),'output':f'{lang}/supplements/S{i}.tex','math_expressions':len(values),'math_sha256':hashlib.sha256(json.dumps(values,ensure_ascii=False).encode()).hexdigest()})
        affiliation='Investigador independiente' if lang=='es' else 'Independent researcher'
        date='Borrador LaTeX -- 28 de noviembre de 2026' if lang=='es' else 'LaTeX working draft -- 28 November 2026'
        origin='Español de referencia v0.4' if lang=='es' else 'English translation v0.2; Spanish reference v0.4'
        supplements='Suplementos matemáticos' if lang=='es' else 'Mathematical supplements'
        main='''% !TeX program = xelatex
% Compile from this directory with XeLaTeX (two passes).
\\documentclass[11pt,a4paper]{article}
\\input{../shared/preamble.tex}
\\hypersetup{pdftitle={TITLE},pdfauthor={A. Peña},pdflang={LANG}}
\\title{TITLE}
\\author{A.\\ Peña\\\\\\small AFFILIATION}
\\date{DATE\\\\\\small ORIGIN}
\\begin{document}
\\maketitle
\\input{../shared/license-notice-LANG.tex}
\\phantomsection\\label{main-start}
\\begin{abstract}
\\input{abstract.tex}
\\end{abstract}
\\input{body.tex}
\\clearpage
% Mathematical supplements S1--S6 follow.
'''.replace('TITLE',title).replace('LANG',lang).replace('AFFILIATION',affiliation).replace('DATE',date).replace('ORIGIN',origin).replace('SUPPLEMENTS',supplements)
        if lang=='es':main=main.replace('\\begin{document}', '\\renewcommand{\\abstractname}{Resumen}\n\\begin{document}')
        main+=''.join('\\input{supplements/S'+str(i)+'.tex}\n' for i in range(1,7))+'\\input{../shared/license-full.tex}\n\\end{document}\n'
        outputs[LATEX/lang/'main.tex']=main
    version=subprocess.check_output(['pandoc','--version'],text=True).splitlines()[0]
    report={'generated_sha256':{str(path.relative_to(LATEX)):hashlib.sha256(data.encode()).hexdigest() for path,data in outputs.items()},'layout_sha256':sha(LATEX/'shared/layout.lua'),'preamble_sha256':sha(LATEX/'shared/preamble.tex'),'license_files_sha256':{str(path.relative_to(ROOT)):sha(path) for path in [ROOT/'COPYING.FDL',*sorted((LATEX/'shared').glob('license-*.tex'))]},'date':'2026-11-28','pandoc':version,'scope':'Math nodes checked byte for byte through the Pandoc LaTeX writer. No Lean execution.','sources':records}
    outputs[LATEX/'SOURCE-MAP.json']=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
    for path,data in outputs.items():
        if args.check:
            if not path.is_file() or path.read_text(encoding='utf-8')!=data:raise ValueError('Regeneration differs: '+str(path))
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(data,encoding='utf-8')
    print(json.dumps({'generated_files':len(outputs),'math_expressions_es':sum(x['math_expressions'] for x in records if x['output'].startswith('es/')),'math_expressions_en':sum(x['math_expressions'] for x in records if x['output'].startswith('en/')),'check_only':args.check}))
if __name__=='__main__':main()
