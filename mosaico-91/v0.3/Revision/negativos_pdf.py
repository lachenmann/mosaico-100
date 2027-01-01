"""Pruebas adversas del control tipográfico. Uso tras cargar PyMuPDF.
python -X utf8 -B negativos_pdf.py manuscrito.pdf suplemento.pdf Sistema91.md Concordancia91.csv
"""
import sys, tempfile
from pathlib import Path
import pymupdf as fitz
from cotejar_pdf import cotejo, extraer, referencia, lineas

def mutar(src, dest, etiqueta, desde, hacia, delta=0):
    with fitz.open(src) as doc:
        for p in doc:
            for s, g in lineas(p):
                if s.startswith(etiqueta) and "=" in s:
                    off = s.index(desde) if isinstance(desde, str) else desde
                    x = g[off]
                    cajas = [c['bbox'] for b in p.get_text('rawdict')['blocks']
                             for line in b.get('lines', []) for span in line['spans']
                             for c in span['chars'] if c['origin']==(x.x,x.y)]
                    assert len(cajas)==1
                    r=fitz.Rect(*cajas[0])
                    # Suprimir solo un carácter y situar otro en la misma posición.
                    caja=fitz.Rect(r.x0+r.width*0.42, r.y0+r.height*0.42,
                                   r.x0+r.width*0.58, r.y0+r.height*0.58)
                    p.add_redact_annot(caja, fill=False)
                    p.apply_redactions()
                    p.insert_text((x.x, x.y+delta), hacia, fontsize=7.0, fontname='tiro')
                    doc.save(dest)
                    return
    raise RuntimeError('Fila no encontrada')

def main():
    article, sup, md, csv = map(Path,sys.argv[1:])
    a, b = referencia(md,csv)
    ref=[[a[i] for i in range(j,91,31)] for j in range(31)]
    cor=[[s] for s in b]
    ejemplos=[
        ("E003, producto e·y₄₁ cambiado a p·y₄₁",False,"E003","e","p",0),
        ("E001, exponente en lugar de subíndice",False,"E001","5","5",-3),
        ("E001, referencia histórica errónea",True,"E001A001",7,"2",0),
        ("E001, índice de Lean erróneo",True,"E001A001",8,"3",0),
    ]
    with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
        for num,(label,is_s,tag,orig,new,dy) in enumerate(ejemplos):
            output=Path(folder)/f"t{num}.pdf"
            mutar(sup if is_s else article,output,tag,orig,new,dy)
            try:
                cotejo(label,extraer(output,is_s),cor if is_s else ref)
            except ValueError as e:
                print("Rechazado",label, str(e).splitlines()[0])
            else: raise RuntimeError('Falso negativo '+label)

if __name__=="__main__": main()
