"""Cotejo de dos PDF de MOSAICO-91 con las fuentes tabulares de referencia.

Uso
    python -X utf8 -B cotejar_pdf.py manuscrito.pdf suplemento.pdf Sistema91.md Concordancia91.csv

Requiere Python >= 3.10 y PyMuPDF. No genera ni modifica archivos.
"""
import argparse
import csv
from dataclasses import dataclass
from pathlib import Path
import re
import unicodedata
try:
    import pymupdf as fitz
except ImportError:
    import fitz

def exige(ok, detalle):
    if not ok:
        raise ValueError(detalle)

def matematica(s):
    t = re.sub(r"y_\{([0-9]+)\}", r"y\1", s.strip())
    t = t.replace(r"\Theta", "Θ").replace(r"\cdot", "·").replace(" ", "")
    pos = r"(?:y[0-9]{1,3}|[ep1234ΘKUES])"
    exige(re.fullmatch(pos + r"[·+]" + pos + "=" + pos, t), repr(s))
    return t

def referencia(md, tabla):
    pares = re.findall(r"(?m)^\|\s*(E[0-9]{3})\s*\|\s*\$([^$]+)\$\s*\|\s*$",
                       md.read_text(encoding="utf-8-sig"))
    codigos = [f"E{n:03}" for n in range(1, 92)]
    exige([k for k, _ in pares] == codigos, "Secuencia en Markdown")
    with tabla.open("r", encoding="utf-8-sig", newline="") as f:
        datos = list(csv.DictReader(f))
    exige(len(datos) == 91, "Longitud de la concordancia")
    articulo, suplemento = [], []
    for n, ((e, q), fila) in enumerate(zip(pares, datos), 1):
        a, i = f"A{n+(n>2):03}", str(n-1)
        tipo = "suma" if "+" in q else "producto"
        bloque = "prefijo" if n <= 33 else "terminal"
        esperado = (e, a, i, tipo, bloque)
        campos = ("id_v02", "id_v01", "indice_Lean", "operacion", "bloque")
        exige(tuple(fila[k] for k in campos) == esperado, f"Metadatos CSV de {e}")
        op = "+" if tipo == "suma" else r"\cdot "
        atomo = fila["operando_1"] + op + fila["operando_2"] + "=" + fila["resultado"]
        exige(atomo == q == fila["ecuacion_latex"], f"Operandos de {e}")
        articulo.append(e + matematica(q))
        suplemento.append(e + a + i + tipo + matematica(q))
    exige(sum("+" in s for s in articulo) == 38, "Recuento de sumas")
    exige(sum("·" in s for s in articulo) == 53, "Recuento de productos")
    return articulo, suplemento

@dataclass(frozen=True)
class Caracter:
    x: float
    y: float
    letra: str

def lineas(pagina):
    """Agrupa por línea de base y vuelve a insertar cifras de subíndice por abscisa."""
    letras = []
    for bloque in pagina.get_text("rawdict", flags=fitz.TEXTFLAGS_RAWDICT &
                                 ~fitz.TEXT_PRESERVE_IMAGES)["blocks"]:
        for linea in bloque.get("lines", []):
            for parte in linea["spans"]:
                for c in parte["chars"]:
                    letra = unicodedata.normalize("NFKC", c["c"])
                    if letra.strip():
                        for k in letra.translate(str.maketrans("⋅∙", "··")):
                            letras.append(Caracter(*c["origin"], k))
    grupos = []
    for c in sorted(letras, key=lambda k: k.y):
        if not grupos or c.y - grupos[-1][0].y > 3.8:
            grupos.append([])
        grupos[-1].append(c)
    for g in grupos:
        orden = sorted(g, key=lambda k: k.x)
        yield "".join(k.letra for k in orden), orden

def extraer(ruta, suplemento=False):
    filas, paginas = [], []
    with fitz.open(ruta) as documento:
        for num, pagina in enumerate(documento, 1):
            for v, chars in lineas(pagina):
                if not suplemento:
                    exige(not re.search(r"A[0-9]{3}", v), f"Rótulo anterior en la página {num}")
                patron = r"^E[0-9]{3}A[0-9]{3}" if suplemento else r"^E[0-9]{3}"
                if not re.match(patron, v) or "=" not in v:
                    continue
                # Se comprueba también que cada índice numérico esté bajo la línea de y.
                for m in re.finditer(r"y([0-9]+)", v):
                    x = chars[m.start()]
                    for c in chars[m.start(1):m.end(1)]:
                        exige(c.y > x.y + .35, f"Subíndice inválido en la página {num}, {v}")
                piezas = re.split(r"(?=E[0-9]{3})", v)[1:]
                exige(len(piezas) == (1 if suplemento else (2 if len(filas) >= 29 else 3)),
                      f"Columnas inesperadas en {ruta.name}, página {num}, {v}")
                filas.append(piezas)
                paginas.append(num)
        total = len(documento)
    return filas, paginas, total

def cotejo(nombre, resultado, patron):
    filas, paginas, total = resultado
    exige(len(filas) == len(patron),
          f"{nombre}, {len(filas)} líneas en vez de {len(patron)}")
    for n, (linea, correcta) in enumerate(zip(filas, patron), 1):
        exige(linea == correcta, f"{nombre}, página {paginas[n-1]}, línea {n}\n"
              f"Lectura {linea}\nReferencia {correcta}")
    print(f"{nombre}. {total} páginas. {sum(map(len,filas))} filas correctas "
          f"en páginas {', '.join(map(str,sorted(set(paginas))))}.")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("manuscrito", "suplemento", "sistema_md", "concordancia_csv"):
        p.add_argument(k, type=Path)
    a = p.parse_args()
    articulo, suplemento = referencia(a.sistema_md, a.concordancia_csv)
    cotejo("Manuscrito", extraer(a.manuscrito), [articulo[i::31] for i in range(31)])
    cotejo("Concordancia", extraer(a.suplemento, True), [[s] for s in suplemento])
    print("E001 a E091. 38 sumas, 53 productos, 91 correspondencias históricas, "
          "91 índices de Lean y 182 ecuaciones cotejadas.")

if __name__ == "__main__":
    main()
