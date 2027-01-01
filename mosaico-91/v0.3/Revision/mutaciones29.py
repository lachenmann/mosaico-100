"""Ensayos de detección de errores en copias temporales de la edición."""
from pathlib import Path
import sys,tempfile,shutil
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base))
from controles import cotejar
sources=['Certificado91/Referencias/Sistema91.md','Manuscrito/MOSAICO-91-Manuscrito-v03.md','Manuscrito/MOSAICO-91-Manuscrito-v03-AMS.tex','Manuscrito/Sistema91.md','Manuscrito/texto.txt','Suplemento/Concordancia91.md','Certificado91/Edicion29.lean','Suplemento/Concordancia91.csv']
with tempfile.TemporaryDirectory() as d:
    root=Path(d)
    for rel in sources:
        (root/rel).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(base/rel,root/rel)
    cotejar(root)
    for ix,a,b in [
        (0,'| A004 |','| A003 |'),(1,'| E003 |','| E002 |'),(2,'E091 &','E092 &'),
        (3,r'p\cdot p=y_{41}',r'p+p=y_{41}'),(4,'E046','A047'),
        (5,'| E091 | A092 | 90 |','| E091 | A092 | 91 |'),
        (6,'⟨3,4,⟨false,0,41,42⟩⟩','⟨3,4,⟨false,0,41,41⟩⟩'),
        (7,'E003,A004,2','E003,A003,2')]:
        p=root/sources[ix]
        before=p.read_text(encoding='utf-8-sig')
        assert a in before,a
        p.write_text(before.replace(a,b,1),encoding='utf-8')
        try:cotejar(root)
        except AssertionError:print('Detectado',sources[ix],a,'->',b)
        else:raise AssertionError('No detectado '+a)
        finally:shutil.copyfile(base/sources[ix],p)
print('OK 8 alteraciones detectadas. Los originales permanecen intactos.')
