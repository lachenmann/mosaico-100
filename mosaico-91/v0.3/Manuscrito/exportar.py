"""Genera el TeX de la edición MA-Artículo de MOSAICO-91 a partir de texto.txt.
Las fronteras de las demostraciones siguen la estructura de la edición 0.3.
"""
from pathlib import Path
import re
home=Path(__file__).resolve().parent
lines=(home/'texto.txt').read_text(encoding='utf-8-sig').strip().splitlines()
assert len(lines)==161 and lines[0].startswith('# Un sistema')
tabla=(home/'Sistema91.md').read_text(encoding='utf-8-sig')
rows=re.findall(r'^\| (E\d+) \| \$(.+?)\$ \|$',tabla,re.M)
assert [k for k,_ in rows]==['E%03d'%n for n in range(1,92)]
mappings=dict(zip('·∀⇒∃∈⇔σ≤↦≥∧…Θ∣≡λβμ',r'\cdot \forall \Rightarrow \exists \in \Leftrightarrow \sigma \le \mapsto \ge \land \ldots \Theta \mid \equiv \lambda \beta \mu'.split()))
mappings['&']=r'\mathbin{\&}'
def formula(x):
 x=x.replace('−','-').replace('l=43M',r'\ell=43M').replace('+l)',r'+\ell)').replace('^{l}',r'^{\ell}')
 x=re.sub(r'(?<=\d) (?=\d{3}\b)',r'\\,',x)
 x=re.sub(r' +(⇒|⇔|∧) +',r' \1 ',x)
 x=re.sub(' {2,}',r'\\quad ',x)
 x=''.join(mappings[c]+' ' if c in mappings else c for c in x)
 x=re.sub(r'(Emite|Sat|CE)',r'\\operatorname{\1}',x)
 x=re.sub(r'(o bien|para todo|para algún natural)',r'\\text{\1}\\ ',x)
 x=x.replace('(mod 2)',r'\pmod{2}').replace(r'\quad \pmod',r'\pmod')
 x=x.replace(r'\text{o bien}\ \quad',r'\text{o bien}\quad')
 return x
def texto(x):
 x=re.sub(r'\[(\d), p\. (\d+)\]',r'\\cite[p.~\2]{ref\1}',x)
 x=x.replace('[1, 2]',r'\cite{ref1,ref2}')
 x=re.sub(r'\[(\d)\]',r'\\cite{ref\1}',x)
 x=re.sub(r'(?<=\d) (?=\d{3}\b)',r'\\,',x)
 x=x.replace('–','--')
 x=re.sub(r'\b(teorema|lema|corolario|apartado) ([1-9]\d*)\b',r'\1~\2',x)
 x=re.sub(r'\b(E\d\d\d) a (E\d\d\d)',r'\1~a~\2',x)
 return x
def inline(x):
 vals=re.split(r'(\$[^$]+\$|\[[A-Za-z][A-Za-z0-9_.]*\])',x)
 def cv(z):
  if z.startswith('$'):return '$'+formula(z[1:-1])+'$'
  if re.fullmatch(r'\[[A-Za-z][A-Za-z0-9_.]*\]',z):
   return r'\MAcodigo{'+z[1:-1].replace('_',r'\_').replace('.',r'.\allowbreak{}')+'}'
  return texto(z)
 return ''.join(map(cv,vals))
title=lines[0][2:]
a=[r"""\documentclass[11pt,reqno]{amsart}
\usepackage{ma-articulo}
\hypersetup{pdftitle={"""+title+r"""},pdfauthor={A. Peña},
 pdfsubject={MOSAICO-91. Prepublicación v0.3. Matemática Abierta}}
\title[MOSAICO-91. Un sistema diofántico universal]{"""+title+r"""}
\author{A. Peña}
\date{1 de enero de 2027}
\thanks{Matemática Abierta. MOSAICO-91, prepublicación v0.3.}
\subjclass[2020]{11D99, 03D25, 03B35}
\keywords{Ecuaciones diofánticas universales, enumerabilidad, verificación formal, Lean}
\begin{document}
\begin{abstract}
"""+inline(lines[3])+r"""
\MAingles{"""+inline(lines[5])+r"""}
\end{abstract}
\maketitle"""]
envs={11:('teorema',13),31:('lema',32),40:('proposicion*',41),52:('lema',54),60:('lema',62),89:('lema',90),96:('lema',97),100:('teorema',102),110:('corolario',113),124:('corolario',127)}
ends={b:f for f,b in envs.values()}
ends.update({k:'proof' for k in [33,42,55,66,93,99,103,105,115,128]})
for i in range(6,154):
 l=lines[i]
 if l=='@' or i==15:continue
 if i in envs:
  what=envs[i][0]
  z=r'\begin{'+what+'}['+l.split('. ',1)[1]+']'
 elif l.startswith('## '):
  z=r'\section{'+l.split('. ',1)[1]+'}'
 elif i==145:
  z=r'\par\medskip\noindent\textbf{Correspondencia con las fuentes.}\par\nopagebreak'
 elif l.startswith('### '):
  z=r'\begin{proof}[Demostración del teorema~1]' if i==104 else r'\subsection*{'+l[4:]+'}'
 elif l.startswith('! '):
  lab,codes=l[2:].split('   ·   ')
  z=r'\par\medskip\noindent\textit{'+lab+r'.}\enspace{\small '+codes+r'}\par\nopagebreak'
 elif l.startswith('= '):
  if i==47 or i==86:
   stop={47:50,86:87}[i]
   z='\\[\n\\begin{gathered}\n'+' \\\\\n'.join(formula(x[2:]) for x in lines[i:stop+1])+'\n\\end{gathered}\n\\]'
  elif i in (48,49,50,87):continue
  else:z='\\[\n'+formula(l[2:])+'\n\\]'
 elif l.startswith('Prueba. '):z=r'\begin{proof} '+inline(l[8:])
 else:z=inline(l)
 if i in ends:z+='\n\\end{'+ends[i]+'}'
 if i in (17,95,131,143):z='\\newpage\n'+z
 a.append(z)
a += [r'\subsection*{Nota de elaboración}',inline(lines[160]),r'\begin{thebibliography}{9}\raggedright']
for i,l in enumerate(lines[155:159],1):
 assert l.startswith('[%s] '%i)
 z=l[4:].replace('–','--').replace('n.º 2',r'n.\textsuperscript{o}~2').replace('n.º 3',r'n.\textsuperscript{o}~3')
 z=re.sub(r'DOI (10\..*)\.$',r'\\href{https://doi.org/\1}{doi:\1}.',z)
 z=re.sub(r'aiXiv 2612\.01861, 2026\. https://aixiv.online/abs/2612.01861',r'\\href{https://aixiv.online/abs/2612.01861}{aiXiv 2612.01861}, 2026.',z)
 z=re.sub(r'(J. P. Jones\. |A. Peña\. )([^.]+)\.',r'\1\\emph{\2}.',z)
 a.append(r'\bibitem{ref'+str(i)+'} '+z)
a.append(r"""\end{thebibliography}
\clearpage
\appendix
\section{Las 91 ecuaciones}
Los parámetros son $e,p$. Los 104 testigos positivos son $y_2,\ldots,y_{106}$ salvo $y_{42}$. Los nueve literales son $1,2,3,4,\Theta,K,U,E,S$. Todas las ecuaciones se satisfacen simultáneamente.
\begin{center}
\small
\setlength{\tabcolsep}{3.2pt}\renewcommand{\arraystretch}{1.27}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}ll ll ll@{}}
\toprule
Fila & Ecuación & Fila & Ecuación & Fila & Ecuación \\
\midrule""")
for i in range(31):
 a.append(' & '.join((rows[k][0]+' & $'+rows[k][1]+'$') if k<91 else ' & ' for k in [i,31+i,62+i])+r' \\')
a.append(r"""\bottomrule
\end{tabular*}
\end{center}
\noindent\small El prefijo E001--E033 contiene 16 sumas y 17 productos. El bloque E034--E091 contiene 22 sumas y 36 productos. Ambos comparten los testigos $y_4,y_{58},y_{65}$.
\end{document}""")
s='\n\n'.join(a[:-32])+'\n'+'\n'.join(a[-32:])+'\n'
s=re.sub(r'(\n\\begin\{(?:lema|proposicion\*?|teorema|corolario|proof)\}\[.*?\]\n)\n',r'\1',s)
s=s.replace('\n\n\\[','\n\\[').replace('\\]\n\n','\\]\n').replace('\\]\n\\section','\\]\n\n\\section')
s=s.replace('\n\\end{proof}\n','\n\\end{proof}\n')
assert len(re.findall(r'\\begin\{proof\}',s))==len(re.findall(r'\\end\{proof\}',s))==10
(home/'MOSAICO-91-Manuscrito-v03-AMS.tex').write_text(s,encoding='utf8',newline='\n')
