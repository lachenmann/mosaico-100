"""Compile the committed LaTeX drafts with an installed XeLaTeX; no Pandoc required."""
from pathlib import Path
import argparse,json,shutil,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lang',choices=['es','en','both'],default='both')
    p.add_argument('--engine',default='xelatex')
    args=p.parse_args();engine=shutil.which(args.engine)
    if not engine:raise SystemExit('XeLaTeX not found; install a TeX distribution or pass --engine PATH')
    records=[]
    for lang in (['es','en'] if args.lang=='both' else [args.lang]):
        out=ROOT/'build/latex'/lang;out.mkdir(parents=True,exist_ok=True)
        cmd=[engine,'-interaction=nonstopmode','-halt-on-error','-file-line-error',
             '-output-directory='+str(out),'-jobname=mosaico-100-'+lang,'main.tex']
        for run in [1,2]:
            with (out/f'pass-{run}.log').open('wb') as stream:
                result=subprocess.run(cmd,cwd=ROOT/'latex'/lang,stdout=stream,stderr=subprocess.STDOUT)
            if result.returncode:
                print((out/f'pass-{run}.log').read_text(errors='replace')[-8000:]);raise SystemExit(result.returncode)
        pdf=out/f'mosaico-100-{lang}.pdf'
        if not pdf.is_file():raise SystemExit('PDF not produced: '+str(pdf))
        records.append({'language':lang,'pdf':str(pdf.relative_to(ROOT)),'exit_code':0})
        print(pdf,flush=True)
    (ROOT/'build/latex/RESULTADO.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':main()
