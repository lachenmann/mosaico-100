# MOSAICO-91

**Un sistema diofántico universal de 91 operaciones**  
A. Peña · Matemática Abierta · Prepublicación v0.3 · Edición MA-Artículo v1.0 · 1 de enero de 2027

[Manuscrito en PDF](MOSAICO-91-Manuscrito-v03-AMS.pdf) · [Versión en texto](Manuscrito/MOSAICO-91-Manuscrito-v03.md) · [Suplemento en PDF](MOSAICO-91-Suplemento-v03-AMS.pdf) · [Las 91 ecuaciones](Manuscrito/Sistema91.md)

Una lista fija de 38 sumas y 53 productos representa, por secciones, todos los conjuntos de positivos enumerados por las máquinas de cinta definidas en el §2. El índice se elige una sola vez para cada máquina. El sistema usa 104 testigos positivos y nueve constantes fijas. El coste de una asignación ya dada excluye las comparaciones, la búsqueda de testigos y la longitud de los enteros.

En este modelo se obtiene $σ ≤ 91$. La numeración del programa cambia respecto de [MOSAICO-100](https://aixiv.online/abs/2612.01861). La [comparación](Suplemento/Comparacion29.md) detalla el paso de 44 sumas y 56 productos a 38 y 53. El enunciado deja abiertos el mínimo global y la prioridad histórica. La prueba de universalidad es independiente de las relaciones de Jones.

## How to check the result

The theorem concerns a fixed simultaneous system of 91 atomic equations over positive integers. An index selects a section that represents the set enumerated by a binary tape machine. The verifier checks a supplied assignment using 38 additions and 53 multiplications. Equality checks, the search for witnesses and the bit length of constants are excluded. See the English abstract and run the two commands below. The explicit theorem is `E32.Apendice.concreto`. The input channel receives the single integer $ep^2$.

## Reproducción desde cero

Se necesitan Python 3.10 o posterior y Lean 4.36.0 con su biblioteca estándar. El archivo `lean-toolchain` fija esa versión para elan. Desde la raíz de este directorio, ejecute en una consola lo siguiente.

```sh
python -X utf8 -B controles.py
python -X utf8 -B Certificado91/certificar.py --destino ../verificacion-91 -j 3
```

El segundo comando requiere un directorio de salida que todavía no exista. Admite de uno a seis procesos. Si el ejecutable no está en la ruta del sistema, defina `LEAN_EXE` con su ruta absoluta. No se descarga ningún paquete de mathlib. En un equipo sin Lean 4.36.0, elan podría necesitar instalar esa versión antes de empezar. No utilice la opción de optimización de Python. Los manifiestos se refieren a los bytes originales, por eso se incluye un archivo `.gitattributes` que conserva los finales de línea.

El primer comando verifica la integridad de los archivos, los recuentos, la concordancia, el control algebraico por eliminación, los ensayos de alteraciones y la transcripción de la tabla de Markdown al módulo de las ecuaciones literales. El segundo recompila 153 módulos y comprueba 501 salidas de `#print axioms`. Las dependencias admitidas son `propext`, `Classical.choice` y `Quot.sound`. Una consulta de axiomas describe las dependencias de un resultado. El número de consultas no mide el número de resultados diferentes.

### Dónde leer cada enunciado

| Pregunta | Fuente |
| --- | --- |
| ¿Cuál es la lista y cuánto cuesta? | [Coste27](Certificado91/lean/Coste27.lean), [Resultado27](Certificado91/lean/Resultado27.lean) |
| ¿Cómo se elige el índice? ¿Qué ocurre en los otros índices? | [Especificacion28](Certificado91/Especificacion28.lean), [Unicidad28](Certificado91/Unicidad28.lean), [Cierre28](Certificado91/Cierre28.lean) |
| ¿Qué se ha renumerado? | [Edicion29](Certificado91/Edicion29.lean), [concordancia](Suplemento/Concordancia91.csv) |
| ¿Cómo se acepta una asignación? | [Verificador29](Certificado91/Verificador29.lean) |
| ¿Dónde están escritas las 91 igualdades en Lean? | [Apendice32](Certificado91/Apendice32.lean), definiciones `tablaC` y `tabla`, teoremas `literalC`, `verifica`, `concreto`, `completa` y `bits` |
| ¿Dónde se demuestra el límite para un solo dato? | [Canal32](Certificado91/Canal32.lean), teoremas `una` y `afin` |

La nueva transcripción se coteja ejecutando `python -B Revision/generarControl32.py Manuscrito/Sistema91.md Certificado91/Apendice32.lean --check`. Para cada asignación, la conjunción coincide por definición con el predicado formal de la lista. Lean prueba la equivalencia con el verificador y el teorema por máquina. El paso de los símbolos del PDF al texto lo controlan programas externos. Las pruebas de `Canal32` reciben como hipótesis la realización de las secciones indicadas en §3. El argumento de que una máquina puede emitir esos conjuntos elementales se da en el texto.

El documento usa E001–E091 desde la versión 0.2. Las etiquetas históricas A se conservan en las fuentes heredadas y en el suplemento. Los archivos `etapa29.py` y `reconstruir.py` reproducen subconjuntos anteriores. La entrada completa es `certificar.py`.

### Edición en MA-Artículo v1.0

El manuscrito y el suplemento conservan la versión científica 0.3. El sufijo AMS identifica la composición en la plantilla de Matemática Abierta. Los 153 módulos Lean no tienen modificaciones. Las fuentes necesarias para compilar el [artículo](Manuscrito/MOSAICO-91-Manuscrito-v03-AMS.tex) y la [concordancia](Suplemento/MOSAICO-91-Suplemento-v03-AMS.tex) se incluyen en sus respectivas carpetas, con copias idénticas de `ma-articulo.sty`. La publicación utiliza `amsart` a 11 puntos, papel carta, Palatino y Pazo Math con `mathpazo`, microtipografía y enlaces en verde petróleo.

Para generar los dos PDF con pdfLaTeX, trabaje en una copia del paquete. Se necesitan una distribución reciente de TeX, los idiomas de Babel para español, las fuentes de PSNFSS, los paquetes AMS y microtype. Desde la raíz de la copia ejecute lo siguiente.

```sh
cd Manuscrito
pdflatex -halt-on-error MOSAICO-91-Manuscrito-v03-AMS.tex
pdflatex -halt-on-error MOSAICO-91-Manuscrito-v03-AMS.tex
cd ../Suplemento
pdflatex -halt-on-error MOSAICO-91-Suplemento-v03-AMS.tex
pdflatex -halt-on-error MOSAICO-91-Suplemento-v03-AMS.tex
```

Cada PDF se genera al lado de su TeX. Los PDF de lectura se encuentran en la raíz. El manifiesto SHA256SUMS corresponde a los archivos recibidos. Si vuelve a componer los PDF, los metadatos y la versión de TeX pueden cambiar sus huellas. Compruebe el manifiesto antes de regenerar.

Para mantener los datos de la edición científica se conservan [texto.txt](Manuscrito/texto.txt), [Sistema91.md](Manuscrito/Sistema91.md), el Markdown de lectura y el CSV del suplemento. Los comandos `python -B Manuscrito/exportar.py` y `python -B Suplemento/exportar.py` reconstruyen los dos TeX a partir de esas fuentes de la versión 0.3. Guarde cualquier edición manual de los TeX por separado antes de usarlos.

### Comprobaciones de composición

Desde la raíz del paquete extraído, con Python 3.10 o posterior y PyMuPDF instalado, ejecute `python -X utf8 -B Revision/controlPDF.py`. La prueba compara las 376 expresiones en línea y las 21 centradas con la fuente TeX precedente conservada en [Revision/Referencia](Revision/Referencia/MOSAICO-91-Manuscrito-v03.tex). Normaliza el espaciado, la escritura de la congruencia y el uso de la ele cursiva en el §7. El apéndice repite la mención de los tres testigos compartidos. El control de los dos PDF revisa por separado las 91 ecuaciones y las 91 correspondencias, incluidos los subíndices. Cuatro pruebas deliberadamente incorrectas verifican la detección de un operando, un subíndice, un rótulo histórico y un índice de la lista.

[Ver registro de comprobaciones](Revision/Edicion-AMS.md)

## Procedencia

Esta versión conserva las 91 ecuaciones de la edición 0.2 y añade el teorema sobre la conjunción literal, la cota estricta de Θ, el límite afín, un resumen en inglés y una guía de reproducción. La nota al final del artículo declara el uso de asistencia de IA. La revisión realizada es interna.

Se conservan el [aviso de licencia del código de origen](Certificado91/LICENSE-CODE.md) y el [texto GPLv3](Certificado91/COPYING). La referencia histórica a la licencia de documentación corresponde al [repositorio de origen](https://github.com/lachenmann/mosaico-100). Este paquete no establece una licencia nueva para el artículo. Las fuentes tipográficas y las herramientas externas se obtienen por separado.
