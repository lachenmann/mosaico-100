"""Controles negativos sobre copias temporales de las fuentes. Python 3.10 o posterior."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,subprocess,shutil
base=Path(__file__).resolve().parent
def verificar():
    if not __debug__: raise RuntimeError("Desactivar -O")
    with TemporaryDirectory(prefix="mosaico28-") as d:
        copia=Path(d)
        (copia/'Referencias').mkdir()
        (copia/'lean').mkdir()
        for p in (base.parent/'Certificado91/lean').glob('*.lean'):
            shutil.copyfile(p,copia/'lean'/p.name)
        src=base.parent/'Certificado91/Referencias/Sistema91.md'
        a=copia/'Referencias/Sistema91.md'
        b=copia/'lean/Coste27.lean'
        shutil.copyfile(src,a)
        orig=a.read_text(encoding="utf-8-sig")
        lean=b.read_text(encoding="utf-8-sig")
        def audita():
            return subprocess.run([sys.executable,'-X','utf8','-B',str(base/'audita28.py'),str(copia)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        r=audita()
        assert r.returncode==0 and r.stdout.strip()==(base/'audita28.txt').read_text(encoding='utf-8-sig').strip(),r.stdout[-350:]
        print("Original aceptado. El registro coincide.")
        for n,ta,tb,la,lb in [
         ('A002, operando en la tabla',r'p\cdot p=y_{41}',r'e\cdot p=y_{41}','',''),
         ('A004, producto convertido en suma','', '', '⟨false,0,41,42⟩','⟨true,0,41,42⟩'),
         ('A092, cambio simultáneo de tabla y lista',r'y_{38}+y_{39}=y_{103}',r'y_{38}+y_{39}=y_{99}','⟨true,38,39,102⟩','⟨true,38,39,98⟩')]:
            if ta:assert orig.count(ta)==1,(n,ta)
            if la:assert lean.count(la)==1,(n,la)
            a.write_text(orig.replace(ta,tb),encoding='utf-8')
            b.write_text(lean.replace(la,lb),encoding='utf-8')
            u=audita()
            assert u.returncode and ('ValueError:' in u.stdout or 'AssertionError' in u.stdout),u.stdout[-490:]
            print(n,'rechazada',u.stdout.splitlines()[-1][:130])
if __name__=='__main__':verificar()
