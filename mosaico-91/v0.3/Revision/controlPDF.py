"""Ejecuta el cotejo tipográfico y las pruebas de alteraciones. Requiere PyMuPDF."""
import sys,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent.parent
if not __debug__:raise RuntimeError("Ejecutar sin optimización")
p=[root/'MOSAICO-91-Manuscrito-v03-AMS.pdf',root/'MOSAICO-91-Suplemento-v03-AMS.pdf',
   root/'Manuscrito/Sistema91.md',root/'Suplemento/Concordancia91.csv']
def test(n,files):
 subprocess.run([sys.executable,'-B','-X','utf8',str(root/'Revision'/n),*map(str,files)],cwd=root,check=True)
test('comparacion.py',[root/'Revision/Referencia/MOSAICO-91-Manuscrito-v03.tex',root/'Manuscrito/MOSAICO-91-Manuscrito-v03-AMS.tex'])
test('cotejar_pdf.py',p)
test('negativos_pdf.py',p)
