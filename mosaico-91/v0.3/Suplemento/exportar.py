"""Reconstruye la concordancia en LaTeX a partir de las 91 filas del CSV."""
from pathlib import Path
import csv
home=Path(__file__).resolve().parent
with (home/'Concordancia91.csv').open(encoding='utf-8-sig', newline='') as f:
    rows=list(csv.DictReader(f))
assert len(rows)==91
a=[r"""\documentclass[11pt,reqno]{amsart}
\usepackage{ma-articulo}
\hypersetup{pdftitle={MOSAICO-91. Concordancia de las 91 ecuaciones},pdfauthor={A. Peña}}
\title[Concordancia de las 91 ecuaciones]{MOSAICO-91. Concordancia de las 91 ecuaciones}
\author{A. Peña}
\date{1 de enero de 2027}
\thanks{Matemática Abierta. Suplemento de \emph{Un sistema diofántico universal de 91 operaciones}, v0.3.}
\begin{document}
\begin{abstract}
Esta concordancia vincula cada ecuación del artículo con su rótulo histórico y su posición en el certificado de Lean. Las tres versiones de MOSAICO-91 conservan los operandos, el resultado y el orden de las filas.
\end{abstract}
\maketitle

\section{Cómo se lee la tabla}
La primera columna identifica las ecuaciones E001 a E091 de las versiones 0.2 y 0.3. La segunda conserva los rótulos de la versión 0.1 en \MAcodigo{Coste27.lean}. La tercera cuenta las posiciones de la lista de Lean a partir de cero.

E001 y E002 conservan sus números. Para buscar una fila posterior en la columna histórica se suma una unidad a su número. Así, E003 corresponde a A004 y E091 a A092. Los nombres de las incógnitas permanecen iguales.

\subsection*{Por qué falta A003}
El paso de 92 a 91 operaciones sustituyó $(e+p)^2+p$ por $ep^2$. Cambiaron las filas A002 y A004 y se suprimieron A003 y su testigo $y_{42}$. Fue preciso adaptar las constantes del receptor. La primera edición conservó los rótulos originales. Las tres ediciones de 91 filas contienen las dos ecuaciones
\[
 p\cdot p=y_{41},\qquad e\cdot y_{41}=y_{43}.
\]
La correspondencia de las páginas siguientes se limita a las ediciones de 91 operaciones.

\section{Recuento y comprobación}
\begin{center}
\begin{tabular*}{.91\linewidth}{@{\extracolsep{\fill}}llrrr@{}}
\toprule
Bloque & Filas & Sumas & Productos & Total\\
\midrule
Prefijo & E001--E033 & 16 & 17 & 33\\
Terminal & E034--E091 & 22 & 36 & 58\\
\midrule
Sistema & E001--E091 & 38 & 53 & 91\\
\bottomrule
\end{tabular*}
\end{center}
Los dos bloques comparten únicamente los testigos $y_4,y_{58},y_{65}$. El archivo \MAcodigo{Concordancia91.csv} separa los operandos y el resultado. La nota \MAcodigo{Comparacion29.md} documenta la comparación con la lista de cien operaciones.

\MAcodigo{E29.rotulos} comprueba la sucesión de etiquetas. \MAcodigo{E29.empareja}, \MAcodigo{E29.sinHueco} y \MAcodigo{E29.inversa} establecen la correspondencia en ambos sentidos. \MAcodigo{E29.identidad} recupera la lista de \MAcodigo{Coste27} y \MAcodigo{E29.coincide} conserva el predicado para todos los parámetros.

El teorema \MAcodigo{E32.Apendice.literalC} identifica la conjunción escrita en Lean con la prueba de la lista para cada asignación."""]

for label,lo,hi in [('Prefijo',0,33),('Bloque terminal I',33,62),('Bloque terminal II',62,91)]:
 sub=rows[lo:hi]
 plus=sum(r['operacion']=='suma' for r in sub)
 a+=[r'\clearpage',r'\section{'+label+'}',r'\noindent '+sub[0]['id_v02']+' a '+sub[-1]['id_v02']+r'.\quad '+str(hi-lo)+' filas, '+str(plus)+' sumas y '+str(hi-lo-plus)+r' productos.',r'\begin{center}',r'\renewcommand{\arraystretch}{'+('1.16' if lo==0 else '1.31')+'}',r'\begin{tabular*}{.98\linewidth}{@{\extracolsep{\fill}}llrll@{}}',r'\toprule',r'Artículo & Histórico & Índice Lean & Operación & Ecuación \\',r'\midrule']
 for i,r in enumerate(sub):
  if i and i%5==0:a.append(r'\addlinespace[2.9pt]')
  a.append(' & '.join([r['id_v02'],r['id_v01'],r['indice_Lean'],r['operacion'],'$'+r['ecuacion_latex']+'$'])+r' \\')
 a+=[r'\bottomrule',r'\end{tabular*}',r'\end{center}']
a.append(r'\end{document}')
(home/'MOSAICO-91-Suplemento-v03-AMS.tex').write_text('\n'.join(a)+'\n',encoding='utf8',newline='\n')
