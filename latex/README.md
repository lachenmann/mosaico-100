# Borradores LaTeX de MOSAICO-100

Dos documentos de trabajo editables, con el manuscrito completo, referencias, apéndices A–D y los seis suplementos:

- Español: [es/main.tex](es/main.tex), derivado de es/v0.4.
- English: [en/main.tex](en/main.tex), derived from en/v0.2.
- Estilo compartido: [shared/preamble.tex](shared/preamble.tex).
- Procedencia de cada fragmento y cotejo de fórmulas: [SOURCE-MAP.json](SOURCE-MAP.json).
- Registro de la compilación de estos borradores: [BUILD-RECORD.json](BUILD-RECORD.json).

La firma es A. Peña, investigador independiente. No se añaden correo, afiliación institucional, licencia ni destino de publicación. El contenido científico y el alcance formal se conservan de las ediciones Markdown. La nueva réplica Windows sigue documentada aparte; no se introduce silenciosamente en los textos históricos.

## Compilar los fuentes incluidos

Se necesita XeLaTeX de una distribución TeX instalada. No se requiere Pandoc para compilar estos archivos. Desde la raíz del repositorio:

```powershell
python -X utf8 -B tools/compilar_latex.py
```

Produce build/latex/es/mosaico-100-es.pdf y build/latex/en/mosaico-100-en.pdf, con dos pasadas para resolver referencias. Para compilar sólo una versión, añada `--lang es` o `--lang en`. `--engine RUTA` permite indicar el ejecutable xelatex. Los logs también quedan bajo build/latex/.

Alternativamente, abra latex/es/main.tex o latex/en/main.tex en TeXstudio y seleccione XeLaTeX. El comentario inicial indica ese motor. Compile desde la carpeta del archivo principal, dos veces. Los archivos auxiliares y PDF locales no se incorporan a Git.

El estilo usa los paquetes fontspec, amsmath, amssymb, mathtools, graphicx, longtable, booktabs, array, calc, etoolbox, fvextra, xcolor, xurl, hyperref, bookmark y newunicodechar. Fuentes: Latin Modern; para código se usa DejaVu Sans Mono si está instalada y, en otro caso, Latin Modern Mono. No se necesita BibTeX: se preserva la bibliografía numerada del manuscrito. Los borradores no están adaptados todavía a una plantilla editorial específica.

## Regenerar desde Markdown

Se usó Pandoc 3.1.11.1. Desde la raíz:

```powershell
python -X utf8 -B tools/generar_latex.py
python -X utf8 -B tools/generar_latex.py --check
```

La primera orden regenera abstract.tex, body.tex, los seis suplementos y main.tex de cada idioma, más SOURCE-MAP.json. La segunda comprueba que coinciden con lo que produciría el Pandoc instalado; una versión diferente de Pandoc puede variar la serialización LaTeX. Ambas órdenes cotejan literalmente los nodos matemáticos de cada conversión: 1.505 expresiones por idioma. Los encabezados conservan los números del Markdown, sin duplicar numeración automática.

Se puede editar el LaTeX para experimentar con el formato. La regeneración sobrescribe esos fragmentos derivados: para cambios científicos permanentes debe registrarse la corrección en las fuentes editoriales mediante una nueva versión y después actualizar la conversión. No se modifican los Markdown sellados durante la generación.

Todas las páginas son verticales. Las tablas anchas se dividen en bloques enlazados por sus identificadores: definiciones y huellas de constantes, y operaciones y dependencias de puertas. Las tablas largas repiten sus encabezados; identificadores y huellas permiten saltos de línea. Los enlaces entre manuscrito y suplementos se resuelven dentro del PDF; los enlaces a artefactos y fuentes apuntan a la instantánea de GitHub de la importación original. El repositorio es privado, por lo que esos enlaces técnicos requieren acceso.

## Alcance de la validación

Ambos documentos se compilaron con XeLaTeX y se revisaron visualmente páginas de portada, matemáticas, tablas y suplementos. La última pasada se comprobó para referencias indefinidas, caracteres ausentes y desbordamientos. Se preservan las fórmulas, no se reescribe ninguna demostración ni se ejecuta Lean. La revisión crítica independiente del inglés sigue pendiente.
