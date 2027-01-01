# MOSAICO-91 · Comparación del coste con Jones y MOSAICO-100

**Etapa 29 · Revisión de las fuentes y del recuento · 29 de diciembre de 2026**

La afirmación más precisa del manuscrito es $\sigma\leq 91$ para la universalidad por secciones en su lenguaje de ecuaciones atómicas. El punto de comparación más cercano es la presentación AM de MOSAICO-100. Una identificación de variables permite expresarla en ese mismo lenguaje con 100 filas. La reducción entre las dos listas es de seis sumas y tres productos. El cambio de código de programa es esencial.

## 1. Qué se verifica

Sean $P=\mathbb Z_{>0}$ y $L$ una lista fija. Cada fila relaciona tres posiciones de una asignación común mediante $x+y=z$ o $xy=z$. Las posiciones contienen parámetros, testigos o constantes fijas positivas. Se pueden repetir. La universalidad significa que para cada conjunto de positivos $W$ enumerable por las máquinas definidas en el manuscrito hay un índice $e\in P$ tal que, para todo $p\in P$,

$$
p\in W\quad\Longleftrightarrow\quad\exists w\in P^k\ L(e,p,w).
$$

La lista y las constantes son las mismas para todos los conjuntos. La elección del índice precede a la entrada. Los límites de 104 incógnitas y nueve constantes describen la construcción de 91 filas. Si se dejan libres ambas cantidades al definir $\sigma$, la comparación de listas se realiza dentro de una misma clase.

**Paso de filas a operaciones.** Dada toda la asignación, se evalúa el lado izquierdo de cada fila con una operación y se compara el resultado con la tercera posición. Por conjunción, se acepta exactamente cuando todas las filas son verdaderas. La evaluación completa de una lista de $m$ filas usa $m$ operaciones aritméticas y $m$ comparaciones de igualdad. Puede hacerse en cualquier orden aunque varias filas tengan la misma salida. El argumento da una cota superior, incluso si otra estrategia de evaluación pudiese ahorrar operaciones.

Para MOSAICO-91 esto supone 38 sumas y 53 productos, además de 91 comparaciones. Si la positividad se comprueba en la interfaz, hay 106 condiciones de dominio para los dos parámetros y los 104 testigos. Se excluyen del presupuesto las comparaciones, la preparación de constantes, la búsqueda de testigos, la traducción del código y la longitud de los enteros. La magnitud importa para otra métrica. La constante $\Theta$ del manuscrito tiene 2 122 317 737 bits, frente a 170 149 bits de la constante homónima de MOSAICO-100.

**Un polinomio único.** Si $R_j$ es la diferencia de los miembros de la fila $j$, la igualdad $\sum_j R_j^2=0$ conserva las soluciones enteras en el dominio fijado y tiene grado a lo sumo cuatro. Una evaluación directa con resta de coste unitario requiere $m$ operaciones de fila, $m$ restas, $m$ cuadrados y $m-1$ sumas finales. Así se obtienen $4m-1=363$ operaciones cuando $m=91$. Es una evaluación concreta, sin pretensión de mínimo. Esta distinción evita atribuir al polinomio combinado el presupuesto demostrado para el sistema.

## 2. Lectura de las fuentes de Jones

| Fuente y localización | Objeto publicado | Magnitud y alcance |
|---|---|---|
| [Jones 1978](https://doi.org/10.2307/2272832), teorema 3, (1.3), pp. 337–338 | Parámetros $x,n$ positivos, 67 incógnitas no negativas, 36 ecuaciones de grado a lo sumo 38 | Atribuye 243 operaciones a la escritura del sistema, contando la resta como suma con signo. Para la ecuación combinada de grado 76 da 350. Anuncia 149 para trabajo posterior. |
| [Jones 1980](https://doi.org/10.1090/S0273-0979-1980-14832-6), pp. 860–862 | Comunicación sin demostraciones. El teorema 3 presenta un sistema sobre positivos con 28 incógnitas y cuatro parámetros $x,z,u,y$. | En p. 862 define el coste por sumas, restas y productos para comprobar una solución propuesta. Atribuye $o=100$ a una modificación del teorema 3 que elimina la ecuación de la gran potencia de $b$. El teorema 5 ofrece la interpretación en términos de pruebas. |
| [Jones 1982](https://doi.org/10.2307/2273588), pp. 552–553 | El teorema 3 vuelve a presentar el sistema. El teorema 4 trata pares número de incógnitas–grado. | La p. 553 cuenta sumas y multiplicaciones, con restas como sumas con signo. Habla de evaluar el polinomio y vuelve a remitir al teorema 3 modificado para $o=100$. Pregunta por el mínimo. |
| Jones 1982, §5, pp. 568–570 | Condiciones (D1)–(D37), utilizadas para reducir el grado | En p. 570 declara 53 variables, elimina 17 e introduce 22 para obtener el par de 58 incógnitas y grado cuatro. La identidad $53-17+22=58$ es un recuento de variables. |

El precedente de 1978 explica la diferencia entre sistema y ecuación. A las 243 operaciones se añaden 36 restas, 36 cuadrados y 35 sumas, lo que reproduce 350. En 1980 y 1982 el pasaje de las cien operaciones remite al teorema 3 modificado. Esos pasajes carecen de una lista desglosada de cien operaciones, de una política completa de reutilización y de un convenio de coste para constantes arbitrarias. Sería excesivo atribuir a Jones la definición exacta de $\sigma$ del manuscrito.

La eventual invalidez de una implicación de (D1)–(D37) exigiría precisar qué resultado depende de ella. Por sí sola dejaría abierta la existencia de otra construcción con cien operaciones. A la inversa, construir un verificador de 91 operaciones bajo convenciones explícitas resulta compatible con una cota superior anterior de cien. La prueba de MOSAICO-91 es independiente de esa controversia.

## 3. Cómo comparar las dos presentaciones de MOSAICO

En [MOSAICO-100, versión española 0.4](https://github.com/lachenmann/mosaico-100/blob/683f43e81e554ec6f92fe714ead4410a5bae8f07/es/v0.4/MOSAICO-100-MANUSCRITO-v0.4.md), el teorema 1 cuenta puertas compartidas de un circuito. El teorema 2 ofrece la variante AM. El apéndice D da cien filas aritméticas y les añade las 28 comparaciones entre hilos del apéndice A. Se cotejaron las operaciones y los índices de esas dos tablas con el [archivo de datos de la misma revisión](https://github.com/lachenmann/mosaico-100/blob/683f43e81e554ec6f92fe714ead4410a5bae8f07/es/v0.4/artefactos/MOSAICO-100-AM.json).

| Presentación | Testigos positivos | Igualdades evaluadas | Sumas | Restas | Productos |
|---|---:|---:|---:|---:|---:|
| MOSAICO-100, circuito con reutilización | 45 | 28 | 28 | 16 | 56 |
| MOSAICO-100, AM publicada | 145 | 128 | 44 | 0 | 56 |
| MOSAICO-100, AM tras identificar hilos y quitar los inactivos | 113 | 100 | 44 | 0 | 56 |
| MOSAICO-91 | 104 | 91 | 38 | 0 | 53 |

**Justificación de la tercera fila.** Los hilos 0 y 1 son parámetros y los hilos 47 a 58 son las doce constantes. Los otros 145 son testigos. Cada comparación auxiliar une dos testigos. Sea $\sim$ la equivalencia generada por esos 28 pares sobre los 159 hilos. Al sustituir cada índice por el menor de su clase, las comparaciones auxiliares se vuelven tautológicas. Toda solución original es constante en cada clase, de modo que determina una solución del cociente. Recíprocamente, copiar el valor de una clase a todos sus miembros satisface todas las comparaciones y recupera las filas originales. La positividad sobrevive en ambos sentidos.

Hay 131 clases. Los 14 índices fijos conservan clases unitarias. De las 117 clases de testigos, cuatro con representantes 28, 32, 33 y 42 no aparecen en las filas resultantes. Al omitirlas quedan 113 testigos activos. En el levantamiento basta asignar 1 a cada clase omitida. Las cien filas conservan sus operaciones y son distintas incluso al permutar los dos primeros miembros. Este recuento proporciona una presentación de referencia y deja abierta la posibilidad de simplificaciones adicionales.

**Cambio de numeración.** En MOSAICO-100 se consulta directamente el código y el valor emitido. MOSAICO-91 asigna al programa positivo $i$ la etiqueta $2q_i$ con $B_0=1$, $q_i=B_i^2+1$ y $B_{i+1}=B_iq_i$. El resultado compara universalidad por secciones. No demuestra que se hayan ahorrado nueve operaciones conservando la misma relación binaria sobre todos los códigos brutos.

### Reproducción

El archivo adjunto `compara_am100.py` contiene los índices y las operaciones, la procedencia exacta y los controles de consistencia. Solo requiere Python 3.9 o posterior. Las dos primeras órdenes funcionan sin conexión ni archivos auxiliares.

```text
python compara_am100.py
python compara_am100.py --json
python compara_am100.py --fuente MOSAICO-100-AM.json
```

La segunda orden devuelve el mapa de los 159 hilos y la lista de las cien filas sustituidas. La tercera permite cotejar los datos con una copia local del original. Se comprobaron por dos procedimientos las clases resultantes, mediante sustitución de etiquetas y mediante componentes conexas del grafo de comparaciones. La conversión conserva cualquier asignación de valores positivos a las doce constantes. El control prescinde de sus expansiones y de las pruebas de universalidad.

## 4. Prioridad y alcance de la bibliografía

- Hatcher y Hodgson, [*Complexity Bounds on Proofs*](https://doi.org/10.2307/2273619), *Journal of Symbolic Logic* 46 (1981), 255–258, delimitan en su extracto la crítica al corolario 1 de Jones de 1978. Es aconsejable hablar de verificación aritmética de testigos y separar la longitud de una deducción formal.
- Bayer y David, [*A Formal Proof of Complexity Bounds on Diophantine Equations*](https://arxiv.org/abs/2505.16963), y Bayer, David, Hassler, Matiyasevich y Schleicher, [*Diophantine Equations over ℤ: Universal Bounds and Parallel Formalization*](https://arxiv.org/abs/2506.20909), estudian pares de número de incógnitas y grado. Una mejora de esos pares no determina por sí sola el coste de comprobar testigos.
- Bacik, Nieuwveld, Ouaknine, Vahanwala, Venkatesh y Wieser, [*On Variable-Bounded Non-Linear Expansions of Presburger Arithmetic*](https://doi.org/10.4230/LIPIcs.LICS.2026.7), LICS 2026, prueba del teorema 27, punto 3, utilizan las cien operaciones de Jones junto con las 58 incógnitas y el grado cuatro para estimar otra cota. Esa cita secundaria carece de un recuento independiente. Conviene evitar inferir de ella la consecución simultánea de los tres parámetros.
- A. Peña, [*Un verificador diofántico universal de cien operaciones aritméticas mediante mosaicos*](https://aixiv.online/abs/2612.01861), aiXiv 2612.01861, 2026. Los enlaces a Git utilizados arriba fijan la revisión consultada. El recuento de 113 testigos activos pertenece a esta nota.

Se examinaron las fuentes primarias de Jones, los materiales citados y búsquedas por expresiones como “universal Diophantine equation”, “arithmetic operations”, “100 additions”, “Jones”, “verificador diofántico” y sus variantes en ruso. En el material localizado no se identificó un antecedente por debajo de 91 con hipótesis comparables. El rastreo es selectivo y no establece prioridad, ausencia de otras construcciones ni optimalidad. La formulación defendible es la cota superior en el modelo declarado y la reducción explícita respecto de la variante AM.

### Referencias primarias de Jones

1. J. P. Jones, [*Three Universal Representations of Recursively Enumerable Sets*](https://doi.org/10.2307/2272832), *Journal of Symbolic Logic* 43(2), 1978, 335–351.
2. J. P. Jones, [*Undecidable Diophantine Equations*](https://doi.org/10.1090/S0273-0979-1980-14832-6), *Bulletin of the American Mathematical Society* (N.S.) 3(2), 1980, 859–862.
3. J. P. Jones, [*Universal Diophantine Equation*](https://doi.org/10.2307/2273588), *Journal of Symbolic Logic* 47(3), 1982, 549–571.

