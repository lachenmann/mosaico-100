"""Compara fórmulas del TeX anterior con la composición de MOSAICO-91 en amsart.
Uso: python -X utf8 -B comparacion.py original.tex edicion-AMS.tex
Se permiten los cambios de espaciado, de presentación y de notación explícitos.
El cotejo de los textos en prosa corresponde a la revisión editorial.
"""
from pathlib import Path
import difflib
import re
import sys

def normaliza(s):
    for old, new in [
        (r"\begin{gathered}", ""), (r"\end{gathered}", ""),
        (r"\ell","l"), (r"\quad", ""), (r"\,", ""), ("~", ""),
        (r"\ ",""), (r"\pmod{2}", "(mod2)"), (r"\text{mod}", "mod")]:
        s = s.replace(old, new)
    return re.sub(r"\s+", "", s)

def formulas(p):
    t = Path(p).read_text(encoding="utf-8-sig")
    en_linea = [normaliza(s) for s in re.findall(r"\$(.+?)\$", t)]
    centradas = [normaliza(s) for bloque in re.findall(r"\\\[(.*?)\\\]",t,re.S)
                 for s in bloque.split(r"\\")]
    return en_linea, centradas

def compara(a, b, cantidad):
    if a != b or len(a) != cantidad:
        raise ValueError("Revisar fórmulas.\n" + "\n".join(difflib.unified_diff(a,b,n=2)))

def main():
    antes, ahora = map(formulas,sys.argv[1:])
    compara(antes[0]+["y_4,y_{58},y_{65}"],ahora[0],377)
    compara(antes[1],ahora[1],21)
    print("Texto matemático comprobado en las dos versiones LaTeX.")
    print("376 expresiones en línea conservadas, incluidas las 91 filas.")
    print("Una mención añadida a los tres testigos compartidos en el apéndice.")
    print("21 expresiones centradas conservadas tras separar entornos agrupados.")

if __name__ == "__main__":
    main()
