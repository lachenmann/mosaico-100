---
title: "¿Bastan 91 operaciones para comprobar que existe una demostración? De Jones a MOSAICO-91"
content-id: MA-ART-0013
version: "3.0"
status: published
author: "A. Peña"
affiliation: "Investigador independiente"
date-created: 2026-10-03
date-modified: 2027-01-01
license: GFDL-1.3-or-later
---

# ¿Bastan 91 operaciones para comprobar que existe una demostración? De Jones a MOSAICO-91

**A. Peña · Matemática Abierta**

Supongamos que alguien acaba de demostrar un teorema y nos ofrece dos sobres. En el primero están las trescientas páginas de la demostración. En el segundo hay una lista de números. Nos asegura que, si hacemos con ellos 38 sumas y 53 multiplicaciones y comprobamos las igualdades que nos indica, sabremos que el teorema tiene una demostración.

Yo abriría los dos. Pero antes de abrir el segundo le preguntaría quién eligió las cuentas.

Si las eligió nuestro interlocutor después de haber visto el teorema, tenemos buenos motivos para desconfiar. Lo extraordinario es que **podemos imprimir la hoja con las 91 cuentas antes de saber de qué teorema vamos a hablar**. Podemos incluso imprimirla antes de elegir la teoría en la que vamos a trabajar.

James P. Jones planteó esta cuestión en términos de cien operaciones. Al intentar explicar su resultado llegamos primero a una construcción de 126 operaciones y después a otra de cien. El 1 de enero de 2027 depositamos en el repositorio del proyecto la prepublicación de **MOSAICO-91**. La nueva lista ahorra nueve operaciones respecto de nuestra construcción de cien con sumas y productos. Para entender qué hemos ganado conviene mirar también el tamaño del segundo sobre.

[Leer la prepublicación](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Manuscrito-v03-AMS.pdf) · [Ver las 91 cuentas](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/Manuscrito/Sistema91.md) · [Consultar las pruebas en Lean](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/README.md)

<a id="contenido"></a>

## Contenido

1. [Qué quiere decir comprobar](#seccion-01)
2. [De una teoría a un programa que enumera teoremas](#seccion-02)
3. [Una hoja para todos los programas](#seccion-03)
4. [Qué cuesta una operación](#seccion-04)
5. [El antecedente de Jones](#seccion-05)
6. [Dos pasajes que conviene distinguir](#seccion-06)
7. [La pregunta que dio origen al proyecto](#seccion-07)
8. [De S126 a MOSAICO-100](#seccion-08)
9. [Un cálculo convertido en un mosaico](#seccion-09)
10. [De cien a 91 operaciones](#seccion-10)
11. [Qué verificó Lean](#seccion-11)
12. [Una cuenta correcta puede ocultar un error](#seccion-12)
13. [Cómo repetir la comprobación](#seccion-13)
14. [¿Podemos bajar a 90?](#seccion-14)
15. [Los dos sobres](#seccion-15)
16. [Dónde leer, comprobar y reutilizar](#seccion-16)

<a id="seccion-01"></a>

## 1. Qué quiere decir comprobar

Pensemos en una ecuación elemental.

$$x^2+y^2=z^2.$$

Si alguien propone $(x,y,z)=(3,4,5)$, hacemos tres multiplicaciones y una suma. Al final comparamos 25 con 25. La comparación es indispensable, aunque hayamos convenido en contar solo las cuatro operaciones aritméticas.

Ahora imaginemos que alguien nos pregunta si existen dos enteros positivos cuyos cuadrados sumen 25. Podemos responder entregándole el 3 y el 4. A esos números que permiten comprobar una afirmación de existencia los llamamos **testigos**.

El segundo sobre contiene testigos. Para que su contenido nos diga algo acerca de un teorema hace falta demostrar, de una vez para siempre, que las cuentas tienen la propiedad que les atribuimos. Ahí reside la mayor parte del trabajo.

<a id="seccion-02"></a>

## 2. De una teoría a un programa que enumera teoremas

Fijemos una teoría $T$ cuyos axiomas puedan enumerarse mediante un algoritmo y cuyas reglas de inferencia tengan una presentación efectiva. Podemos examinar posibles derivaciones por etapas y enumerar las conclusiones de las derivaciones válidas.

Toda prueba auténtica es finita. Utiliza un número finito de axiomas, que acabarán apareciendo en la enumeración. Si la búsqueda está organizada para que ninguna derivación quede postergada indefinidamente, cada teorema aparecerá finalmente.

Así obtenemos un programa que emite los códigos de los teoremas de $T$. Si escribimos $c(\sigma)>0$ para una codificación positiva y efectiva del enunciado $\sigma$, la propiedad buscada es

$$T\vdash\sigma\quad\Longleftrightarrow\quad\text{el enumerador de }T\text{ emite }c(\sigma).$$

Aquí hablamos de **demostrabilidad en $T$**. Que un enunciado pueda demostrarse en una teoría y que sea verdadero en la interpretación que nos interesa son preguntas distintas. Si la prueba no existe, la búsqueda puede continuar para siempre.

<a id="seccion-03"></a>

## 3. Una hoja para todos los programas

El teorema de Davis, Putnam, Robinson y Matiyasevich establece que todo conjunto computablemente enumerable admite una representación diofántica. La pertenencia al conjunto se puede expresar mediante la existencia de soluciones de una ecuación polinómica en números naturales.

En MOSAICO-91 trabajamos con una lista fija de igualdades. Reservamos dos lugares para los parámetros $e$ y $p$, y otros 104 para los testigos. Todos ellos son enteros positivos. Hay además nueve constantes fijas. Para cada máquina de cinta binaria de la clase descrita en el manuscrito elegimos una etiqueta positiva $e$. Hecha esa elección, para cualquier entero positivo $p$ se cumple la equivalencia

$$
p\in W\quad\Longleftrightarrow\quad \exists\,\mathbf y\in\mathbb Z_{>0}^{104}\;\;L(e,p,\mathbf y).
$$

Aquí $W$ reúne los números que emite la máquina y $L$ dice que se cumplen simultáneamente las 91 igualdades. Si un testigo aparece en cinco de ellas, tiene que valer lo mismo en las cinco.

El orden en que hemos elegido los números importa. Si la máquina enumera los teoremas de una teoría, podemos escribir su etiqueta en la hoja con tinta. Dejamos a lápiz el lugar de $p$, donde irá el código del enunciado que nos interese hoy. Mañana podremos borrarlo y escribir el de otro enunciado. La tinta permanece.

<a id="seccion-04"></a>

## 4. Qué cuesta una operación

Cada fila de la nueva lista pide una suma o una multiplicación y una comparación. Si nos entregan los valores de $a$, $b$ y $c$, para comprobar $ab=c$ hacemos un producto y miramos si coincide con $c$.

En esta manera de contar, multiplicar dos números de una cifra cuesta lo mismo que multiplicar dos enteros de un millón de cifras. Las nueve constantes están disponibles de antemano. Quedan fuera de la cuenta las comparaciones, la comprobación de la positividad, la preparación de las constantes y la búsqueda de los testigos.

Hay una consecuencia que vale la pena anticipar. Una de las constantes de MOSAICO-100 ocupa 170 149 bits. La que desempeña el papel correspondiente en MOSAICO-91 ocupa **2 122 317 737 bits**. Si guardáramos solamente los dígitos binarios de esta última, a ocho por byte, necesitaríamos algo más de 265 megabytes. Esa constante se puede guardar una sola vez y reutilizar en todas las verificaciones. El tamaño de los testigos del sobre es otra cuestión.

<a id="seccion-05"></a>

## 5. El antecedente de Jones

En 1978, James P. Jones publicó un sistema universal al que asignó 243 operaciones. En la página 862 de su artículo de 1980 habló de comprobar una solución con cien operaciones. En 1982 volvió sobre el cálculo y explicó su aplicación a los códigos de los teoremas.

Al leer una afirmación tan breve es fácil imaginar a un matemático que sustituye una demostración de trescientas páginas por una de cien pasos. Volvamos a los sobres. La longitud de la demostración del primero puede seguir siendo de trescientas páginas. La cuenta de Jones concierne a lo que hacemos con los números del segundo.

<a id="seccion-06"></a>

## 6. Dos pasajes que conviene distinguir

Al seguir las referencias de Jones encontramos dos pasajes que conviene leer por separado. En la página 553 de su artículo de 1982, Jones remite el cálculo de cien operaciones a una modificación del teorema 3 de la página anterior. Las 37 relaciones de la sección 5 pertenecen a otra construcción.

Esta distinción importa al examinar las dificultades que encontramos en algunas de esas relaciones. Aun si una de ellas resultara defectuosa, habría que probar que el defecto alcanza también al argumento de las cien operaciones. Esa cuestión sigue abierta.

Nuestra prueba de 91 operaciones es independiente de aquellas relaciones. La comparación que podemos repetir fila por fila es la que hacemos con la versión de MOSAICO-100 que utiliza únicamente sumas y productos.

<a id="seccion-07"></a>

## 7. La pregunta que dio origen al proyecto

Este trabajo comenzó al intentar explicar el resultado de Jones. Quería contar cómo se llega a cien. Para eso necesitaba poder poner las ecuaciones delante del lector y decirle dónde estaba la primera operación, dónde la segunda y dónde la centésima.

Contarlas era solo una parte del problema. También había que demostrar que, cada vez que la máquina emite un número, existen testigos para todas las igualdades. Y había que recorrer el camino de vuelta. ¿Qué impide que unos números hábilmente escogidos satisfagan las cuentas aunque la máquina jamás haya emitido ese valor?

<a id="seccion-07-1"></a>

### Publicación, revisión y reproducibilidad

En la investigación se utilizaron modelos de lenguaje para explorar argumentos, escribir código y revisar textos. La nueva prepublicación detalla la asistencia de OpenAI Codex. El suplemento AM-v1 de MOSAICO-100 procede de la revisión de Claude. La responsabilidad de la exposición corresponde al autor. Los créditos y la procedencia de las contribuciones se conservan en los materiales de cada versión.

MOSAICO-91 está disponible como prepublicación con revisión interna. La comprobación formal permite que otra persona repita una parte precisa de la revisión. Queda pendiente la evaluación académica externa.

<a id="seccion-08"></a>

## 8. De S126 a MOSAICO-100

La primera versión de este artículo presentaba S126. Con la convención de aquella etapa podíamos comprobar una asignación en 126 operaciones. El certificado de entonces se conserva en el apéndice.

Después llegamos a cien de dos maneras. En una de ellas calculábamos un resultado intermedio una sola vez y lo reutilizábamos donde hiciera falta. En la otra, que llamamos AM, escribíamos las relaciones mediante sumas y multiplicaciones. Esta segunda forma permite comparar las cuentas con las de MOSAICO-91.

Para pasar de cien a 91 cambiamos también el modo de numerar los programas. Por eso, si uno conserva el número de programa de la edición anterior y lo escribe en la hoja nueva, puede acabar formulando otra pregunta.

<a id="seccion-09"></a>

## 9. Un cálculo convertido en un mosaico

Imaginemos que fotografiamos la cinta de una máquina después de cada paso y ponemos las fotografías una debajo de otra. Al recorrer una fila vemos la cinta en un instante. Al bajar a la siguiente podemos preguntar qué ha cambiado.

En un paso, la máquina lee una casilla, escribe un símbolo, cambia de estado y puede mover la cabeza. La mayor parte de la cinta queda intacta. Para saber si dos filas consecutivas son compatibles basta examinar qué ocurre en pequeñas vecindades. Las fichas del mosaico describen las combinaciones permitidas.

La dificultad siguiente es aritmética. Queremos expresar mediante unas pocas cuentas las condiciones que cumpliría un mosaico de tamaño desconocido. Para ello se agrupan filas enteras en los dígitos de números grandes. Quien haya sumado a mano sabe lo que ocurre cuando una columna produce un acarreo. Aquí un acarreo mal situado podría cambiar una casilla de la cinta representada. Parte de la demostración consiste en justificar por qué podemos leer cada región sin que se mezcle con las demás.

<a id="seccion-10"></a>

## 10. De cien a 91 operaciones

MOSAICO-100, en su presentación original, empleaba 45 testigos positivos. Las 28 igualdades exigían en conjunto 28 sumas, 16 restas y 56 productos. Al pasar a la presentación AM aparecían 145 testigos y 128 igualdades. De estas últimas, 28 se limitaban a exigir que dos posiciones tuvieran el mismo valor. Se pueden identificar esas posiciones sin hacer una sola operación aritmética.

Así queda la cuenta que interesa para comparar ambas listas.

| Lista | Sumas | Productos | Total |
|:---|---:|---:|---:|
| MOSAICO-100 AM | 44 | 56 | 100 |
| MOSAICO-91 | 38 | 53 | 91 |
| Ahorro | 6 | 3 | 9 |

La lista de MOSAICO-91 se divide en un primer bloque de 33 igualdades y un bloque final de 58. Cada fila cuesta una operación. El [suplemento](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Suplemento-v03-AMS.pdf) permite seguir las 91 filas desde el artículo hasta el código.

<a id="ultima-operacion"></a>

### Dónde se ahorró la última operación

Cuando ya habíamos llegado a 92, todavía empleábamos tres operaciones para reunir los dos datos de entrada en un solo número. Calculábamos $(e+p)^2+p$. Primero sumábamos, luego multiplicábamos la suma por sí misma y por fin añadíamos $p$.

Miremos ahora las filas E002 y E003 de la lista publicada.

$$
p\cdot p=y_{41},\qquad e\cdot y_{41}=y_{43}.
$$

Con dos productos obtenemos $ep^2$. La dificultad se aprecia en este ejemplo.

$$
10\cdot 6^2=360=40\cdot 3^2.
$$

Quien recibe 360, ¿cómo sabe si le enviamos un 6 con la etiqueta 10 o un 3 con la etiqueta 40?

La libertad que teníamos desde el principio era elegir los números de los programas. Podemos reservar el 10 y dejar el 40 fuera de esa numeración. Naturalmente, necesitamos una regla que funcione para todos los programas y todas las entradas positivas.

Las etiquetas que usamos tienen la forma $2q_i$. Los números $q_i$ son coprimos dos a dos y ninguno es un cuadrado. Los dos primeros que se emplean para los programas son 5 y 101, de modo que las etiquetas correspondientes son 10 y 202.

Si dividimos 360 por 2 obtenemos 180. En su descomposición $180=2^2\cdot 3^2\cdot 5$ hay una sola potencia con exponente impar. Entre las etiquetas elegidas, solo la del 5 puede producir ese exponente impar. Al dividir por 5 queda 36 y recuperamos el 6.

El argumento general cabe en unas líneas. Cada $q_i$ tiene algún factor primo con exponente impar. Multiplicar por un cuadrado conserva esa imparidad. Ningún otro $q_j$ contiene ese primo, de modo que en $q_j r^2$ su exponente sería par. Así podemos distinguir dos etiquetas diferentes. Conocida la etiqueta, la positividad determina la entrada.

¿Cómo se consigue una lista así? Empezamos con el 2 como auxiliar. Cada vez multiplicamos todos los números que llevamos, elevamos el producto al cuadrado y sumamos uno. Así aparecen $2^2+1=5$ y $(2\cdot 5)^2+1=101$. El número nuevo deja resto uno al dividirlo por cualquiera de los anteriores y cae estrictamente entre dos cuadrados consecutivos. Es justo lo que necesitábamos.

Para que el cambio funcionara hubo que modificar además las constantes que describen cómo se lee el dato. La prueba de que la lista realiza esa lectura está en los apartados 3 a 8 del [manuscrito](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Manuscrito-v03-AMS.pdf).

<a id="seccion-11"></a>

## 11. Qué verificó Lean

Lean es un asistente de pruebas. Para leer el resultado nuevo se puede abrir directamente [Apendice32.lean](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/Certificado91/Apendice32.lean). Allí están escritas las 91 igualdades. El teorema `E32.Apendice.concreto` enlaza esa lista con las emisiones de cada máquina. En un sentido garantiza que toda emisión positiva admite testigos. En el otro garantiza que una solución en la sección elegida certifica una emisión auténtica.

El ejemplo de 360 deja una pregunta. Si el 40 no se ha elegido como etiqueta, ¿qué sucede cuando de todas formas lo escribimos en la hoja? El teorema `E32.Apendice.completa` describe la relación también para los índices que quedaron fuera de la numeración. En particular, las parejas $(10,6)$ y $(40,3)$ reciben la misma respuesta. También se demuestra que, si escribimos un índice impar, ninguna entrada positiva admite testigos.

La aplicación a los teoremas de una teoría presupone que disponemos de un procedimiento efectivo que enumera las derivaciones válidas y sus conclusiones. La justificación general de ese paso forma parte del argumento escrito. El enunciado sobre las 91 ecuaciones parte de una máquina ya especificada.

<a id="seccion-12"></a>

## 12. Una cuenta correcta puede ocultar un error

En una etapa de MOSAICO-100 se eliminó una comprobación que parecía prescindible. El recorte permitía cambiar una salida declarada de $1$ a $4194305$ conservando una de las igualdades de ensamblaje. Los testigos compartían un bit que la condición suprimida debía excluir.

Esa igualdad aislada dejaba pasar la alteración. MOSAICO-100 conservó la restricción necesaria. En los casos formalmente comprobados, $(501196,1)$ admite testigos y $(501196,4194305)$ no admite ninguno.

En MOSAICO-91 hicimos a propósito otro ensayo. En una copia de la tercera fila cambiamos la $e$ por una $p$. Seguían siendo 38 sumas y 53 productos, aunque ahora las dos filas producían $p^3$. El programa que coteja las tablas detectó el cambio y Lean rechazó la identificación de la tabla alterada con la certificada. Se puede leer la [salida de esa prueba](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/registro/Alteracion32.txt).

<a id="seccion-13"></a>

## 13. Cómo repetir la comprobación

Hay una comprobación al alcance de quien quiera leer el artículo con lápiz y papel. Abra la página 10 del PDF, siga las filas E002 y E003 y busque qué otras filas utilizan $e$ o $p$ directamente. Después puede comparar lo que encontró con la [transcripción en Lean](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/Certificado91/Apendice32.lean).

Quien prefiera repetir los controles automáticos puede descargar el [paquete completo](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/MOSAICO-91-Prepublicacion-v03-AMS.zip). Desde la carpeta descomprimida, con Python 3.10 o posterior, ejecute lo siguiente.

```sh
python -X utf8 -B controles.py
```

Este paso verifica las huellas de los archivos, las operaciones y la correspondencia entre las tablas. Para reconstruir las pruebas desde las fuentes se necesita además Lean 4.36.0 y una carpeta de destino que todavía no exista.

```sh
python -X utf8 -B Certificado91/certificar.py --destino ../verificacion-91 -j 1
```

El [registro de la reconstrucción](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/registro/Lean91v03.log) documenta 153 módulos y 501 consultas sobre los axiomas de los que dependen los resultados. Son consultas, algunas sobre resultados relacionados. No representan 501 teoremas distintos. El control de las fórmulas impresas en los PDF se realiza por separado, como explica la [guía de reproducción](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/README.md).

<a id="seccion-14"></a>

## 14. ¿Podemos bajar a 90?

¿Se podría hacer lo mismo con 90 operaciones? Para responder afirmativamente bastaría construir una lista adecuada y demostrar que funciona. Para responder negativamente habría que excluir todas las listas posibles de 90 operaciones o menos en el modelo elegido, incluidas las que utilicen otra numeración de los programas.

Podemos, sin embargo, responder una pregunta más pequeña. ¿Podríamos sustituir los dos productos de la entrada por una sola suma o un solo producto de $e$ y $p$? Supongamos que el resto del sistema solo ve el resultado de esa operación. Elijamos una máquina que emite todos los enteros positivos y otra que nunca emite nada. Llamemos $a$ y $b$ a sus respectivas etiquetas.

La primera máquina emite $b$. La segunda jamás emite $a$. Necesitamos, pues, respuestas distintas para $(a,b)$ y $(b,a)$. Pero tanto la suma como el producto dan el mismo resultado al intercambiar los dos números. Si solo llega ese dato, es imposible distinguir los casos.

El [apartado 3 del manuscrito](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Manuscrito-v03-AMS.pdf) extiende el argumento a otras formas de reunir los dos datos en un solo número. Queda la posibilidad de integrar la entrada en otras filas o de acortar otra parte de la lista.

El resultado establece una **cota superior de 91**. Quedan abiertas la cuestión del mínimo y la comparación histórica exacta con Jones. Tampoco reclamamos prioridad bibliográfica.

<a id="seccion-15"></a>

## 15. Los dos sobres

Volvamos a los sobres. Si alguien nos entrega números que pasan las 91 cuentas para la etiqueta de nuestra teoría y el código del enunciado, sabemos que hay una demostración. Todavía podemos ignorar por completo la idea que la hizo posible.

Hay además una asimetría. Si una de las cuentas falla, hemos aprendido que esos números concretos no sirven. Podría llegar mañana otro sobre con unos números que sí sirvan. ¿Y si nunca llega? La hoja de las 91 cuentas puede quedarse para siempre sobre la mesa sin darnos la respuesta.

Por eso abriría también el primer sobre.

<a id="seccion-16"></a>

<a id="materiales"></a>

## 16. Dónde leer, comprobar y reutilizar

Para estudiar MOSAICO-91, recomiendo comenzar por el [artículo en PDF](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Manuscrito-v03-AMS.pdf) y tener a mano el [suplemento](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/MOSAICO-91-Suplemento-v03-AMS.pdf). La [guía del depósito](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/README.md) indica dónde encontrar cada enunciado, sus hipótesis y el código que lo comprueba.

Para reconstruir el paso anterior están la [ficha técnica de MOSAICO-100](https://matematicaabierta.cl/blog/mosaico-100-ficha-tecnica.html), el [manuscrito español](https://github.com/lachenmann/mosaico-100/blob/main/paper/mosaico-100-es.pdf), la [traducción inglesa](https://github.com/lachenmann/mosaico-100/blob/main/paper/mosaico-100-en.pdf) y las [instrucciones de reproducción de esa versión](https://github.com/lachenmann/mosaico-100/blob/main/REPRODUCIR.md).

Este artículo divulgativo se distribuye bajo GNU FDL 1.3 o posterior. Para el código y los manuscritos, consulte los avisos de licencia y procedencia de cada edición.

<a id="apendice-a"></a>

## Apéndice A. El primer certificado

El [certificado S126-REPRO v1.0](https://matematicaabierta.cl/assets/articles/ma-art-0013/S126_REPRO_v1.0.zip) documenta la construcción de 126 operaciones. Se conserva para que el lector pueda reconstruir el punto de partida. Las pruebas en Lean de las versiones de cien y de 91 operaciones se distribuyen por separado.

<a id="bibliografia"></a>

## Bibliografía y fuentes

- James P. Jones, «Three Universal Representations of Recursively Enumerable Sets», *The Journal of Symbolic Logic* 43(2), 1978, pp. 335–351. [DOI](https://doi.org/10.2307/2272832).
- James P. Jones, «Undecidable Diophantine Equations», *Bulletin of the American Mathematical Society* 3(2), 1980, pp. 859–862. [DOI](https://doi.org/10.1090/S0273-0979-1980-14832-6).
- James P. Jones, «Universal Diophantine Equation», *The Journal of Symbolic Logic* 47(3), 1982, pp. 549–571. [DOI](https://doi.org/10.2307/2273588).
- Yuri V. Matiyasevich, «Diophantine Representation of Enumerable Predicates», *Mathematics of the USSR-Izvestiya* 5(1), 1971, pp. 1–28. [DOI](https://doi.org/10.1070/IM1971v005n01ABEH001004).
- A. Peña, *MOSAICO-100*, manuscrito español v0.4 y traducción inglesa v0.2. [Manuscritos y código](https://github.com/lachenmann/mosaico-100) · [Reproducción en Windows](https://github.com/lachenmann/mosaico-100/blob/main/ACTA-REPLICA-WINDOWS-v0.4.md).
- A. Peña, *Un sistema diofántico universal de 91 operaciones*, prepublicación v0.3, 1 de enero de 2027. [Texto de referencia](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/Manuscrito/MOSAICO-91-Manuscrito-v03.md) · [Comparación con la lista de cien operaciones](https://github.com/lachenmann/mosaico-100/blob/4127cef879b417cab8ff20e092f8dceeccbe5284/mosaico-91/v0.3/Suplemento/Comparacion29.md) · [Versión del depósito](https://github.com/lachenmann/mosaico-100/commit/4127cef879b417cab8ff20e092f8dceeccbe5284).

**Historial de este artículo**

- El 6 de octubre de 2026, la versión 1.2 presentó el trabajo de Jones y S126.
- El 28 de noviembre de 2026, la versión 2.0 incorporó MOSAICO-100. Se publicó el 2 de diciembre.
- El 1 de enero de 2027, la versión 3.0 incorporó MOSAICO-91, la comparación de costes y las instrucciones para comprobar las 91 ecuaciones.

Copyright © 2026–2027 A. Peña. Se permite copiar, distribuir y modificar este documento bajo GNU FDL 1.3 o posterior, sin secciones invariantes, sin textos de cubierta delantera y sin textos de cubierta trasera. [Texto completo de la licencia](https://github.com/lachenmann/mosaico-100/blob/main/COPYING.FDL).
