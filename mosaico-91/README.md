# MOSAICO-91 · Un sistema diofántico universal de 91 operaciones

**A. Peña · Matemática Abierta · 1 de enero de 2027**  
Prepublicación v0.3 · Edición MA-Artículo v1.0 · Revisión interna

[Artículo en PDF](v0.3/MOSAICO-91-Manuscrito-v03-AMS.pdf) · [Suplemento en PDF](v0.3/MOSAICO-91-Suplemento-v03-AMS.pdf) · [Artículo en Markdown](v0.3/Manuscrito/MOSAICO-91-Manuscrito-v03.md) · [ZIP completo](MOSAICO-91-Prepublicacion-v03-AMS.zip)

## El resultado

Para cada máquina de cinta binaria del §2 se elige un entero positivo $e$ que depende solo de la máquina. Para todo entero positivo $p$, la máquina emite $p$ si y solo si las [91 ecuaciones](v0.3/Manuscrito/Sistema91.md) admiten una asignación común de 104 testigos positivos. La lista y sus nueve constantes son fijas. El canal de entrada usa $ep^2$.

La verificación de una asignación dada cuesta **38 sumas y 53 productos**. Las comparaciones de igualdad, la comprobación del dominio, la búsqueda de testigos, la preparación de las constantes y la longitud en bits de los enteros quedan fuera del recuento. En particular, la constante $\Theta$ tiene 2 122 317 737 bits. La cota superior $\sigma\leq 91$ se refiere a este modelo.

| Construcción | Sumas | Productos | Total |
| --- | ---: | ---: | ---: |
| [MOSAICO-100, variante AM](../es/v0.4/artefactos/MOSAICO-100-AM.json) | 44 | 56 | 100 |
| [MOSAICO-91](v0.3/Suplemento/Comparacion29.md) | 38 | 53 | 91 |

La diferencia de nueve operaciones se calcula bajo la misma convención de coste. La nueva construcción cambia la numeración de los programas y las constantes. La demostración de universalidad es independiente del sistema impreso de Jones. Quedan abiertas la optimalidad global, la prioridad histórica y la cuestión de la representación en ese sistema.

## Del manuscrito al certificado

| Para comprobar | Consulte |
| --- | --- |
| El enunciado sobre la tabla literal | [Apendice32.lean](v0.3/Certificado91/Apendice32.lean), en particular `E32.Apendice.concreto`, `completa` y `bits` |
| La lista, el coste y el teorema de partida | [Coste27.lean](v0.3/Certificado91/lean/Coste27.lean) y [Resultado27.lean](v0.3/Certificado91/lean/Resultado27.lean) |
| La aceptación de una asignación | [Verificador29.lean](v0.3/Certificado91/Verificador29.lean) |
| La relación entre E001–E091, los rótulos anteriores y los índices de Lean | [Tabla CSV](v0.3/Suplemento/Concordancia91.csv) y [Edicion29.lean](v0.3/Certificado91/Edicion29.lean) |
| El alcance del límite para un solo dato | [Canal32.lean](v0.3/Certificado91/Canal32.lean) y las hipótesis del §3 |
| Las fuentes y el método de edición | [LaTeX del manuscrito](v0.3/Manuscrito/MOSAICO-91-Manuscrito-v03-AMS.tex), [LaTeX del suplemento](v0.3/Suplemento/MOSAICO-91-Suplemento-v03-AMS.tex) y [acta de composición](v0.3/Revision/Edicion-AMS.md) |

## Cómo reproducir la comprobación

La [guía completa](v0.3/README.md) incluye una introducción en inglés, los requisitos, las instrucciones para regenerar los PDF y la separación entre pruebas formales y controles editoriales. Los comandos siguientes se ejecutan desde la raíz del repositorio con Python 3.10 o posterior, sin optimización. Si utiliza el ZIP, empiece dentro del directorio extraído y omita la línea `cd`.

```sh
cd mosaico-91/v0.3
python -X utf8 -B controles.py
python -X utf8 -B Certificado91/certificar.py --destino ../verificacion-91 -j 1
```

El primer comando de Python comprueba las huellas y la correspondencia de las tablas. El segundo requiere Lean 4.36.0 y una carpeta de salida nueva. Usa un solo proceso de compilación a la vez. Reconstruye 153 módulos con la biblioteca estándar y controla 501 salidas de `#print axioms`. Las dependencias admitidas son `propext`, `Classical.choice` y `Quot.sound`. La [salida de la reconstrucción limpia de v0.3](registro/Lean91v03.log) corresponde a las mismas fuentes Lean que la edición AMS. La [comprobación de los PDF](v0.3/Revision/controlPDF.py) se ejecuta por separado con PyMuPDF.

Los dos controles complementarios siguientes presuponen el repositorio completo. Ejecútelos desde la misma carpeta `mosaico-91/v0.3` después de la reconstrucción. El primero coteja el antecedente AM con su archivo de datos. El segundo introduce en una copia temporal un cambio de operando en E003 y comprueba que lo detectan tanto el cotejo como Lean.

```sh
python -X utf8 -B Suplemento/compara_am100.py --fuente ../../es/v0.4/artefactos/MOSAICO-100-AM.json
python -X utf8 -B ../registro/alteracion32.py . ../verificacion-91
```

Consulte los resultados registrados del [cotejo AM](registro/comparacion.log) y de la [prueba negativa](registro/Alteracion32.txt). El error de Lean en esta última es el rechazo esperado de la tabla alterada.

## Registro de la edición

El [manifiesto interno](v0.3/SHA256SUMS) cubre los 289 archivos que acompañan al propio manifiesto. El [inventario del depósito](SHA256SUMS) permite verificar el ZIP y los registros adicionales. La huella SHA-256 del ZIP distribuido es `3b0d8c1a1b6026e1d19935f93d696e15023589d45a7a6255d1944bbbc03c71c4`. El [antecedente de MOSAICO-100](https://github.com/lachenmann/mosaico-100/commit/683f43e81e554ec6f92fe714ead4410a5bae8f07) queda identificado por su revisión de Git.

Para citar esta edición, indique A. Peña, *Un sistema diofántico universal de 91 operaciones*, Matemática Abierta, prepublicación v0.3, edición MA-Artículo v1.0, 1 de enero de 2027, y la revisión de Git o la huella del ZIP.

Se mantienen el [aviso del código](../LICENSE-CODE.md) y la [GPLv3](../COPYING). La referencia documental heredada en el certificado remite al [aviso histórico de MOSAICO-100](../LICENSE-DOCUMENTATION.md). Este depósito no añade una licencia nueva para el artículo. La nota final del manuscrito describe el uso de asistencia de IA.

El desarrollo queda en pausa en esta versión. La evaluación académica externa queda pendiente.
