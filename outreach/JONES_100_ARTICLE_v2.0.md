---
title: "¿Puede cualquier teorema demostrarse con 100 operaciones? De Jones a MOSAICO-100"
content-id: MA-ART-0013
version: "2.0"
status: canonical-ready
author: "A. Peña"
affiliation: "Investigador independiente"
date-created: 2026-10-03
date-modified: 2026-11-28
license: GFDL-1.3-or-later
---

# ¿Puede cualquier teorema demostrarse con 100 operaciones? De Jones a MOSAICO-100

**A. Peña · Matemática Abierta**

Una demostración puede ocupar cientos de páginas. ¿Cómo podría comprobarse mediante cien operaciones aritméticas? La respuesta exige distinguir el razonamiento que produce una prueba de los números que certifican su existencia. Esa distinción guio una investigación de Matemática Abierta que hoy cuenta con un sistema explícito de cien operaciones y una demostración formal comprobada en Lean.

La primera versión de este artículo presentaba S126, una construcción de 126 operaciones. Esta actualización incorpora **MOSAICO-100**: sus ecuaciones, el recuento preciso, la verificación formal y los límites del resultado. La cota histórica de cien operaciones se atribuye a James P. Jones. Nuestro trabajo ofrece una construcción independiente con sus artefactos y fuentes de reproducción; no establece una nueva prioridad histórica ni determina el mínimo posible.

**Lectura técnica:** [paper en español — PDF](https://github.com/lachenmann/mosaico-100/blob/main/paper/mosaico-100-es.pdf) · [English paper — PDF](https://github.com/lachenmann/mosaico-100/blob/main/paper/mosaico-100-en.pdf) · [repositorio y reproducción](https://github.com/lachenmann/mosaico-100) · [PDF y fuentes LaTeX](https://github.com/lachenmann/mosaico-100/tree/main/paper).

Los manuscritos son borradores previos al envío, acompañados por sus suplementos. La disponibilidad pública de una prueba formal no equivale a arbitraje académico.

<a id="contenido"></a>

## Contenido

1. [Qué significa comprobar con cien operaciones](#seccion-01)
2. [De una teoría a un programa que enumera teoremas](#seccion-02)
3. [De programas a ecuaciones](#seccion-03)
4. [Qué cuenta como operación](#seccion-04)
5. [El antecedente de Jones](#seccion-05)
6. [Lo que la investigación histórica deja abierto](#seccion-06)
7. [La pregunta que dio origen al proyecto](#seccion-07)
8. [De S126 a MOSAICO-100](#seccion-08)
9. [Un cálculo convertido en un mosaico](#seccion-09)
10. [Dos formas de contar exactamente cien](#seccion-10)
11. [Qué verificó Lean](#seccion-11)
12. [Un fallo que enseñó a conservar una condición](#seccion-12)
13. [Qué significa reproducir la certificación](#seccion-13)
14. [Lo que sigue abierto](#seccion-14)
15. [Qué cambia para el lector](#seccion-15)
16. [Dónde leer, comprobar y reutilizar](#seccion-16)

<a id="seccion-01"></a>

## 1. Qué significa comprobar con cien operaciones

Pensemos en una ecuación elemental:

$$x^2+y^2=z^2.$$

Si alguien propone $(x,y,z)=(3,4,5)$, comprobarla requiere tres multiplicaciones y una suma, seguidas de una comparación. Encontrar la terna y demostrar un teorema general sobre todas las ternas son otras tareas.

La certificación diofántica lleva esta idea mucho más lejos. Una colección de números puede satisfacer un sistema diseñado para representar la existencia de una computación o de una demostración. A esos números auxiliares los llamamos **testigos**. Comprobar el sistema proporciona evidencia sobre lo que representa porque previamente hemos demostrado la corrección de la representación.

El presupuesto de cien operaciones pertenece a esa comprobación aritmética. No mide las inferencias de una prueba, el trabajo de descubrirla ni el tiempo que tarda una computadora en multiplicar enteros enormes. Tampoco incluye la búsqueda de los testigos.

<a id="seccion-02"></a>

## 2. De una teoría a un programa que enumera teoremas

Fijemos una teoría $T$ cuyos axiomas puedan enumerarse mediante un algoritmo y cuyas reglas de inferencia tengan una presentación efectiva. Podemos examinar posibles derivaciones por etapas y enumerar las conclusiones de las derivaciones válidas.

Toda prueba auténtica es finita. Utiliza un número finito de axiomas, que acabarán apareciendo en la enumeración. Si la búsqueda está organizada para que ninguna derivación quede postergada indefinidamente, cada teorema aparecerá finalmente.

Así obtenemos un programa que emite los códigos de los teoremas de $T$. Si escribimos $c(\sigma)>0$ para una codificación positiva y efectiva del enunciado $\sigma$, la propiedad buscada es

$$T\vdash\sigma\quad\Longleftrightarrow\quad\text{el enumerador de }T\text{ emite }c(\sigma).$$

Aquí hablamos de **demostrabilidad en $T$**. Identificarla con la verdad requeriría hipótesis adicionales sobre la teoría. Enumerar tampoco equivale a decidir: si una prueba no existe, una búsqueda puede continuar para siempre.

<a id="seccion-03"></a>

## 3. De programas a ecuaciones

El teorema de Davis–Putnam–Robinson–Matiyasevich establece que los conjuntos computablemente enumerables tienen representaciones diofánticas: pertenecer a uno de ellos equivale a que cierta ecuación polinómica tenga una solución en números naturales.

MOSAICO-100 ofrece una representación concreta de una relación universal de emisión. Una vez fijada la numeración de programas del paper, para todo $e,p>0$ se demuestra

$$\operatorname{Emite}(e,p)\quad\Longleftrightarrow\quad\exists\mathbf w\in\mathbb Z_{>0}^{45}\;\operatorname{MOSAICO}(e,p,\mathbf w).$$

El predicado de la derecha significa que **las 28 igualdades del sistema se cumplen simultáneamente**, con una misma asignación de testigos. Una dirección garantiza que toda emisión admite testigos; la otra impide que una solución certifique una emisión inexistente.

Para relacionarlo con la demostrabilidad se compone esta equivalencia con el enumerador de la sección anterior. Conviene distinguir el alcance de ambas piezas: la equivalencia entre emisión y MOSAICO está formalizada en Lean; la construcción general que lleva una presentación efectiva arbitraria de una teoría a su enumerador conserva parte de su justificación en la prueba matemática escrita.

<a id="seccion-04"></a>

## 4. Qué cuenta como operación

Una cota sólo se entiende después de fijar sus reglas. En el modelo del paper, cada suma, resta o multiplicación de enteros cuesta una operación. Una multiplicación cuenta una vez aunque sus operandos tengan miles de cifras. Las comprobaciones de igualdad y del dominio positivo se exigen, pero quedan fuera de ese presupuesto aritmético.

Las constantes enteras fijas son entradas gratuitas del cálculo. Algunas son enormes: una de ellas tiene **170.149 bits** y codifica información de la tabla de fichas. Su tamaño está declarado, pero no se paga una operación por cada bit. Esto limita cualquier comparación con modelos que restrinjan los coeficientes o cobren su escritura.

También importa la reutilización. Si calculamos $u=a+b$ y usamos $u$ en varias igualdades, un circuito compartido paga esa suma una sola vez. Evaluar por separado todas las expresiones puede costar más. El paper distingue esas convenciones y presenta una variante que evita compartir resultados entre ecuaciones.

<a id="seccion-05"></a>

## 5. El antecedente de Jones

En 1978, James P. Jones publicó un sistema universal al que asignó 243 operaciones. En 1980 formuló su resultado sobre la certificación aritmética de la demostrabilidad con cien sumas y multiplicaciones de enteros. El presupuesto aritmético pequeño tiene, por tanto, un antecedente publicado que este proyecto reconoce expresamente.

El resultado no promete que una demostración larga se transforme en cien aplicaciones de las reglas originales de inferencia. La evidencia cambia de forma: se entrega un testigo numérico cuya validez se comprueba mediante un sistema aritmético universal.

La construcción MOSAICO-100 se estudia con su propio modelo de coste y sus constantes explícitas. Alcanzar el mismo número no basta para identificar todos sus requisitos con los de la construcción histórica ni para afirmar una mejora sobre ella.

<a id="seccion-06"></a>

## 6. Lo que la investigación histórica deja abierto

La edición anterior distinguía el sistema publicado de 243 operaciones, el anuncio de una reducción a 149 y la afirmación posterior de cien. Esas distinciones documentales siguen siendo necesarias: un anuncio no proporciona por sí solo las ecuaciones ni el recuento de la construcción anunciada.

El expediente consultado no permitió reconstruir todos los pasos históricos. Esto describe el alcance de nuestra investigación documental; no demuestra que una construcción no existiera o que nunca se publicara. MOSAICO-100 tampoco resuelve automáticamente esa cuestión. Sus ecuaciones y certificados constituyen otro objeto, con procedencia propia.

<a id="seccion-07"></a>

## 7. La pregunta que dio origen al proyecto

El trabajo comenzó intentando explicar el resultado de Jones de manera que un lector pudiera seguir sus pasos. La pregunta pedagógica se convirtió en una exigencia concreta: disponer de las ecuaciones, justificar sus dos implicaciones y exhibir las operaciones que se cuentan.

En el proceso se utilizaron modelos de lenguaje para explorar argumentos, escribir código y revisar textos. Las afirmaciones se sostienen en las pruebas, los artefactos y las comprobaciones documentadas. La responsabilidad de la exposición corresponde al autor. Los informes históricos y la contribución formal de Claude se conservan con su crédito; no se presentan como arbitraje humano.

<a id="seccion-07-1"></a>

### Publicación, revisión y reproducibilidad

Son comprobaciones distintas. Una lectura matemática examina los argumentos; una compilación Lean comprueba términos de prueba contra definiciones y enunciados precisos; la reproducción exige poder repetir el procedimiento con las fuentes e insumos identificados. La evaluación académica externa puede examinar además el alcance, la comparación histórica y la relevancia del resultado.

<a id="seccion-08"></a>

## 8. De S126 a MOSAICO-100

S126 fue un resultado anterior del proyecto: un sistema con un verificador de 126 operaciones bajo la convención declarada entonces. Su certificado y sus límites permanecen disponibles como registro histórico. No hay que reinterpretar sus verificaciones como si hubieran certificado anticipadamente el sistema actual.

La investigación posterior produjo otra construcción. MOSAICO-100 alcanza cien operaciones y añade una cadena formal que enlaza el sistema con la emisión de un programa. La edición AM muestra, además, cómo conservar ese presupuesto usando sólo sumas y productos y sin compartir resultados entre ecuaciones.

El cambio de estado es preciso: el artículo ya puede presentar una construcción explícita de cien operaciones con pruebas formales y reproducciones documentadas. El mínimo exacto sigue sin conocerse.

<a id="seccion-09"></a>

## 9. Un cálculo convertido en un mosaico

Una computación puede representarse mediante una sucesión de configuraciones: el estado de una máquina, sus datos y la instrucción siguiente. Si disponemos esas configuraciones en filas, las reglas de transición se convierten en restricciones entre posiciones vecinas.

El mosaico reúne esas restricciones. Las fichas permitidas describen pasos válidos; las fronteras fijan cómo comienza la ejecución y cómo se reconoce una emisión. Las filas se empaquetan mediante enteros grandes. La aritmética debe asegurar que la lectura de los dígitos no mezcle regiones distintas ni permita acarreos espurios.

Otra parte del sistema utiliza soluciones de ecuaciones de Pell para imponer las relaciones de tamaño y de índice necesarias. El paper desarrolla esas piezas y prueba cómo se ensamblan. La explicación mediante filas y fichas ayuda a orientarse; las condiciones exactas son las ecuaciones y los lemas de los suplementos.

<a id="seccion-10"></a>

## 10. Dos formas de contar exactamente cien

La presentación original tiene **45 testigos positivos y 28 igualdades**. Su circuito comparte resultados intermedios y utiliza

$$28\text{ sumas}+16\text{ restas}+56\text{ productos}=100.$$

La presentación AM utiliza **145 testigos positivos y 128 igualdades**, con

$$44\text{ sumas}+56\text{ productos}=100.$$

En esta segunda presentación los valores intermedios se introducen como testigos y se enlazan por igualdades. Cada relación aritmética se escribe una vez; no se vuelve a evaluar una subexpresión compartida en cada ecuación. Las restas se sustituyen por relaciones de suma adecuadas, con el tratamiento de signos y positividad que demuestra la normalización.

El incremento de testigos e igualdades es parte de la construcción, no una contradicción con el presupuesto. El número cien cuenta operaciones aritméticas bajo las reglas expuestas; no cuenta todas las comparaciones ni todos los números que se entregan.

Ambas presentaciones representan la misma emisión. Expandir cada aparición de las expresiones originales en árboles de cálculo costaría 232 operaciones. Compartir resultados sólo dentro de cada igualdad da 191. Esas dos evaluaciones deben distinguirse del circuito global de cien y de la presentación AM.

<a id="seccion-11"></a>

## 11. Qué verificó Lean

Lean es un asistente de pruebas. Sus términos formales permiten comprobar que los enunciados declarados se siguen de las definiciones y de los axiomas utilizados.

La cadena formal de MOSAICO-100 demuestra ambas direcciones entre emisión y existencia de testigos, verifica el coste y enlaza la presentación original con AM. El suplemento AM-v1 compone la emisión con el verificador de cien puertas y las constantes de su JSON. Ese suplemento procede de la revisión de Claude y está identificado aparte del sello histórico H100-3.

Las comprobaciones de los terminales documentados declaran únicamente los axiomas habituales `propext`, `Classical.choice` y `Quot.sound`. Esto describe sus dependencias formales. Para entender qué certifican hay que leer también sus enunciados y definiciones: compilar una fórmula cuyo significado se hubiera descrito mal no corregiría por sí solo la descripción.

La construcción general de enumeradores de teorías no queda enteramente formalizada por esos terminales. El artículo mantiene visible esa frontera entre la prueba escrita y la verificación del kernel.

<a id="seccion-12"></a>

## 12. Un fallo que enseñó a conservar una condición

Durante una reducción previa se eliminó una comprobación que parecía prescindible. El recorte permitía cambiar una salida declarada de $1$ a $4194305$ conservando una de las igualdades de ensamblaje. Los testigos compartían un bit que la condición suprimida debía excluir.

Era un fallo de la construcción recortada: esa igualdad aislada no bastaba. El sistema final conservó la restricción necesaria. En los casos formalmente comprobados, $(501196,1)$ admite testigos y $(501196,4194305)$ no admite ninguno.

Los dos ejemplos ayudan a comprender el problema; la corrección universal del sistema final se apoya en el teorema general. No se obtiene una afirmación para todos los programas a partir de una batería finita de casos.

<a id="seccion-13"></a>

## 13. Qué significa reproducir la certificación

Una reproducción debe identificar las fuentes, los JSON, la versión de Lean y los comandos. Las huellas SHA-256 permiten detectar cambios respecto de los insumos registrados; por sí solas no prueban un teorema.

La reproducción fría documentada en Linux recompiló con Lean 4.36.0 los 207 módulos del núcleo y los diez adicionales, además del suplemento AM-v1. La ejecución local posterior en Windows completó también esa cadena. Los registros distinguen la compilación real de los controles editoriales y de los ensayos sintéticos que no ejecutan Lean.

El repositorio contiene fuentes e insumos seleccionados para repetir esa receta; no es una copia íntegra del ZIP histórico de 2.175 archivos. Su nuevo lanzador de integración está documentado, pero todavía no tiene una ejecución completa propia de Lean. Esa limitación no debe confundirse con las reproducciones anteriores de los scripts científicos.

El tiempo y la memoria pueden ser considerables. El presupuesto matemático de cien operaciones no es el coste de compilar toda la prueba ni una promesa sobre los recursos necesarios para buscar testigos.

<a id="seccion-14"></a>

## 14. Lo que sigue abierto

La construcción establece cotas superiores de cien en los modelos DAG y AM especificados. Mostrar un sistema con cien operaciones no demuestra que sea imposible construir otro con noventa y nueve.

También siguen abiertas la comparación histórica específica y la formalización completa del compilador general de presentaciones efectivas. La regeneración independiente de toda la tabla de fichas conserva una cuestión documental declarada en el expediente. La primera traducción inglesa está completa y cotejada; su lectura crítica separada sigue pendiente.

Resolver esas tareas puede reforzar la presentación o ampliar su alcance. Ninguna autoriza a atribuir hoy al resultado una optimalidad, una prioridad o un tramo formal que no se haya establecido.

<a id="seccion-15"></a>

## 15. Qué cambia para el lector

La afirmación sorprendente adquiere ahora un objeto que se puede inspeccionar: un sistema fijo, constantes explícitas, un circuito con cien operaciones y pruebas que conectan su satisfacción con una computación universal.

Para una teoría presentada efectivamente, el puente escrito permite trasladar esa relación a la existencia de una demostración. Los números del certificado pueden ser gigantescos y encontrarlos puede ser tan difícil como la búsqueda original. Lo que se comprime es el número de operaciones aritméticas de la comprobación, bajo una convención precisa.

Esa precisión es parte del interés del resultado: obliga a separar existencia, búsqueda, tamaño y verificación. Cada una responde a una pregunta diferente.

<a id="seccion-16"></a>
<a id="materiales"></a>

## 16. Dónde leer, comprobar y reutilizar

El [repositorio MOSAICO-100](https://github.com/lachenmann/mosaico-100) reúne los manuscritos, los JSON, las fuentes Lean y los procedimientos. El [paper español](https://github.com/lachenmann/mosaico-100/blob/main/es/v0.4/MOSAICO-100-MANUSCRITO-v0.4.md) es el texto de referencia. La [versión inglesa](https://github.com/lachenmann/mosaico-100/blob/main/en/v0.2/MOSAICO-100-MANUSCRIPT-en-v0.2.md) deriva de él. Los [PDF de lectura y la receta LaTeX](https://github.com/lachenmann/mosaico-100/tree/main/paper) ofrecen el artículo con apéndices y seis suplementos.

Quien quiera comprobar los artefactos puede comenzar por `REPRODUCIR.md`. Allí se distingue la verificación de integridad de la recompilación formal y se indican los requisitos.

El texto original del paper y esta divulgación se distribuyen bajo **GNU Free Documentation License 1.3 o posterior, sin secciones invariantes ni textos de cubierta**. Las fuentes bibliográficas y los componentes de terceros conservan sus derechos y procedencia. El código original Lean, Python y Lua se distribuye bajo GNU GPLv3. El repositorio especifica el alcance de las licencias por tipo de material.

<a id="apendice-a"></a>

## Apéndice A. La edición anterior y su certificado

El certificado S126-REPRO v1.0 pertenece a la etapa anterior y se conserva como [material histórico de MA](https://matematicaabierta.cl/assets/articles/ma-art-0013/S126_REPRO_v1.0.zip). Las versiones anteriores permanecen en la historia del artículo y en la bóveda. Este enlace no sustituye los artefactos de MOSAICO-100 ni acredita una compilación Lean de S126.

<a id="bibliografia"></a>

## Bibliografía y fuentes de esta actualización

- James P. Jones, «Three Universal Representations of Recursively Enumerable Sets», *The Journal of Symbolic Logic* 43(2), 1978, pp. 335–351. [DOI](https://doi.org/10.2307/2272832).
- James P. Jones, «Undecidable Diophantine Equations», *Bulletin of the American Mathematical Society* 3(2), 1980, pp. 859–862. [DOI](https://doi.org/10.1090/S0273-0979-1980-14832-6).
- James P. Jones, «Universal Diophantine Equation», *The Journal of Symbolic Logic* 47(3), 1982, pp. 549–571. [DOI](https://doi.org/10.2307/2273588).
- Yuri V. Matiyasevich, «Diophantine Representation of Enumerable Predicates», *Mathematics of the USSR-Izvestiya* 5(1), 1971, pp. 1–28. [DOI](https://doi.org/10.1070/IM1971v005n01ABEH001004).
- A. Peña, *MOSAICO-100*, manuscrito español v0.4, apéndices y suplementos S1–S6; primera traducción inglesa v0.2. [Manuscritos y código](https://github.com/lachenmann/mosaico-100).
- [Disponibilidad de datos y código](https://github.com/lachenmann/mosaico-100/blob/main/es/v0.4/DISPONIBILIDAD-DATOS-Y-CODIGO.md) y [acta de reproducción local Windows](https://github.com/lachenmann/mosaico-100/blob/main/ACTA-REPLICA-WINDOWS-v0.4.md). La presente actualización es editorial; no documenta una nueva ejecución de Lean.

**Historial:** v1.2, 6 de octubre de 2026: exposición de Jones y S126. v2.0, 28 de noviembre de 2026: nueva exposición centrada en MOSAICO-100, conservando `MA-ART-0013` y la dirección web del artículo. Revisión editorial de publicación: 2 de diciembre de 2026.

Copyright © 2026 A. Peña. Se permite copiar, distribuir y modificar este documento bajo GNU FDL 1.3 o posterior, sin secciones invariantes, sin textos de cubierta delantera y sin textos de cubierta trasera. [Texto completo de la licencia](https://github.com/lachenmann/mosaico-100/blob/main/COPYING.FDL).

