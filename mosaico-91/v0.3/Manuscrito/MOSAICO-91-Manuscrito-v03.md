# Un sistema diofántico universal de 91 operaciones

**A. Peña   ·   Matemática Abierta   ·   Prepublicación v0.3   ·   1 de enero de 2027**

## Resumen

Construimos una lista fija de 38 sumas y 53 productos que representa por secciones a todos los conjuntos de enteros positivos enumerados por máquinas de cinta binaria. Las 104 incógnitas son positivas. Nueve constantes fijas están disponibles sin coste. El dato que recibe el verificador es $ep^{2}$. Una familia explícita de etiquetas permite recuperar a la vez el programa y la entrada en las secciones elegidas. Determinamos además la relación que define la lista en los demás índices. En particular, toda sección de índice impar es vacía. Lean 4 verifica el enunciado sobre las 91 ecuaciones del apéndice.

### Abstract

A fixed system of 38 additions and 53 multiplications represents every set of positive integers enumerated by a binary tape machine as one of its sections. It uses 104 positive witnesses and nine fixed constants. The verifier receives $ep^{2}$, with an explicit choice of program indices. We characterize the other sections and prove that no single affine input with natural coefficients suffices. The Lean 4 proof refers directly to the 91 equations in the appendix.

## 1. Qué se cuenta

Una fila tiene una de las formas

$$
x + y = z\quad \text{o bien}~\quad x \cdot\quad y = z.
$$

Cada letra designa una posición de la lista de parámetros, testigos y constantes. Se permite repetir posiciones. La conjunción es simultánea. Una incógnita puede ser resultado de varias filas, y todas deben satisfacerse con un mismo valor. El coste es la longitud de la lista. La comparación de los miembros, la búsqueda de los testigos, su positividad y el tamaño en bits de las constantes quedan fuera del recuento.

Escribimos $P$ para los enteros estrictamente positivos y, para cualesquiera naturales $e,p$, escribimos $\operatorname{Sat}(e,p)$ para la existencia de una asignación positiva que satisface la lista del apéndice. Una sección es el conjunto $\operatorname{Sat}_{e}$ de los $p$ de $P$ para los cuales se cumple $\operatorname{Sat}(e,p)$.

### Teorema 1. Universalidad por secciones

Hay una lista fija de 91 filas que sirve para todo conjunto $W$ de positivos enumerable por una máquina del apartado 2. Con 104 testigos y las nueve constantes positivas indicadas en el apéndice, esta lista satisface

$$
\forall\quad W\quad ( \operatorname{CE}(W)\quad \Rightarrow\quad \exists\quad e \in\quad P\quad \forall\quad p \in\quad P\quad [ p \in\quad W\quad \Leftrightarrow\quad \operatorname{Sat}(e,p) ] ).
$$

Si $\sigma $ es el coste mínimo en este modelo, entonces $\sigma\quad \le\quad 91$. El cuantificador sobre la lista y sus constantes precede al que recorre los conjuntos. El índice puede depender de la máquina que enumera $W$ y se mantiene fijo para todas sus entradas.

**Clasificación MSC 2020   ·   11D99, 03D25, 03B35**

## 2. Numeración y alcance de la mejora

La cinta es bilateral, con blanco 0 y alfabeto binario. El estado inicial es 0 y la cinta empieza en blanco. Una transición determinista cambia el estado, escribe un bit, mueve la cabeza a la izquierda o a la derecha o la deja quieta. También emite silencio, un bit o una marca de fin. Un acumulador inicialmente nulo se actualiza por $a \mapsto\quad 2a+b$ al emitir el bit $b$. La marca de fin emite el acumulador si es positivo y lo reinicia. El control de la máquina nunca lee el acumulador.

La relación $\operatorname{CE}(W)$ significa que existe una máquina finita de esta clase cuyas emisiones positivas forman $W$. El valor en cero es irrelevante. En la formalización, las dos mitades de la cinta se representan mediante pilas. El compilador traduce sus acciones a programas de contadores y conserva el conjunto de valores emitidos. Para la máquina $M$ da un código positivo $i(M)$ tal que

$$
p \in\quad W\quad \Leftrightarrow\quad \operatorname{Emite}(i(M), p)\quad \text{para todo}~ p \in\quad P.
$$

La relación de la derecha es la del intérprete de programas de contadores. La corrección de la compilación se usa en la forma del teorema `FJ10.Cinta.emite_iff`. Solo necesitamos el sentido que proporciona un código para cada máquina.

### Antecedentes y convenciones

Jones estudió el coste de representar relaciones universales mediante ecuaciones diofánticas [1, 2]. Una comparación numérica exige precisar a la vez el lenguaje, el dominio y la numeración. La presentación sin restas de MOSAICO-100 [3] verifica 128 igualdades con 145 testigos positivos, 44 sumas y 56 productos. Allí se cuentan por separado las igualdades y las operaciones necesarias para evaluar sus dos miembros. El apartado 11 precisa la comparación. En [3] los parámetros son directamente el código y la entrada del enumerador elegido.

La lista de este trabajo usa 91 igualdades atómicas. Con respecto a esa presentación se cuentan seis sumas y tres productos menos. La diferencia de numeración es sustantiva. En la nueva lista, la sección destinada al programa $i$ lleva la etiqueta $2q_{i}$. En general, una consulta a la sección $i$ tiene otro significado.

El paso inmediato desde la versión de trabajo de 92 filas reemplaza el dato $(e+p)^{2}+p$ por $ep^{2}$. Desaparece una operación al pasar de tres a dos, y cambian las constantes que describen el receptor. Conservar el receptor anterior invalidaría la sustitución. La demostración es independiente de las relaciones impresas por Jones.

## 3. Dos productos para el dato de entrada

Cada programa necesita una etiqueta que permita distinguir sus datos de los que proceden de otros programas. Para $i \ge\quad 0$ definimos

$$
B_{0} = 1,\quad q_{i} = B_{i}^{2}+1,\quad B_{i+1} = B_{i} q_{i}.
$$

Los primeros $q_{i}$ son 2, 5, 101 y 1 020 101. El programa de código positivo $i$ recibe la sección $e_{i}=2q_{i}$. El receptor trabajará con el valor $v=q_{i}p^{2}$ y la lista aritmética con $d=2v$.

### Lema 2. Unicidad de la lectura

Si $q_{i}p^{2}=q_{j}r^{2}$ y $p,r$ son positivos, entonces $i=j$ y $p=r$.

Prueba. Para $i<j$, el entero $q_{i}$ divide a $B_{j}$, de modo que $q_{j}$ deja resto 1 al dividirse por $q_{i}$. Los dos factores son coprimos. A su vez, $q_{i}$ se encuentra estrictamente entre los cuadrados de $B_{i}$ y $B_{i}+1$. Algún primo interviene en $q_{i}$ con exponente impar. En la igualdad propuesta tendría exponente impar a la izquierda y par a la derecha. El caso $j<i$ se excluye del mismo modo. Si coinciden los índices, la positividad da la igualdad de las entradas.

### El conjunto que reconoce el receptor

Fijamos un intérprete para la relación

$$
V(v)\quad \Leftrightarrow\quad \exists\quad i,r \in\quad P\quad [ \operatorname{Emite}(i,r)\quad \land\quad v = q_{i}r^{2} ].
$$

Una forma de reconocer este conjunto consiste en recorrer por etapas los programas y sus tiempos de ejecución, y comparar con $v$ los valores codificados de sus emisiones. La realización empleada por la lista se identifica con esta relación para todo natural $v$ en `E21.Universal.imagen`. Por el lema 2, para $i,p$ positivos, $V(q_{i}p^{2})$ equivale a $\operatorname{Emite}(i,p)$.

### Una limitación local

Supongamos que toda la dependencia de $e,p$ pasa por un solo dato, obtenido sin bifurcaciones mediante sumas y productos. Es necesario representar la sección plena, la vacía y cada segmento de 1 a $k$ positivo. Una máquina puede contar en binario, guardar silencio o emitir una lista finita. Si falta un parámetro, las secciones son todas iguales o cada una es plena o vacía. Si se usa una sola operación con ambos, el dato es simétrico. Una sección plena de índice $a$ y otra vacía de índice $b$ darían respuestas distintas al mismo dato en $(a,b)$ y $(b,a)$. Dos operaciones son, pues, óptimas para esta forma de entrada.

### Proposición. Límite de los datos afines

Ningún dato $ae+bp+c$, con coeficientes naturales y un receptor fijo arbitrario, permite representar todos los segmentos iniciales finitos.

Prueba. Si $b=0$, la respuesta es independiente de $p$. Sea $b>0$. En una sección que termina en $k\ge 1$, el valor $x=ae+bk+c$ se acepta y todo $x+br$, con $r\ge 1$, se rechaza. En cada clase módulo $b$ puede haber a lo sumo un valor final de este tipo. Hay, por tanto, a lo sumo $b$ valores finales posibles. Esto contradice $x\ge k$ para todo $k$ positivo. El argumento se formaliza en `E32.Canal.afin`. Queda abierta la posibilidad de integrar la entrada en otras filas.

## 4. Las 33 primeras filas

Usamos $x \mathbin{\&}\quad y$ para la conjunción bit a bit de dos naturales. Su anulación equivale a que los soportes binarios sean disjuntos. En este apartado y en el siguiente, todas las igualdades abreviadas son consecuencias o sustituciones de filas del apéndice. Los símbolos auxiliares del razonamiento carecen de coste adicional.

En el orden de la tabla, $(y_{2},\ldots ,y_{14})$ significa $(R,W,J,g,h,t,u,G,C,k,X,Y,A)$. Escribimos $Q=y_{40}$, $a=y_{58}$, $b=y_{62}$ y $m=y_{65}$. Las filas E002 y E003 imponen $d=y_{43}=ep^{2}$. Al eliminar las variables intermedias queda el sistema

$$
R = \Theta +g = d+h,\quad W = Rt,\quad J = Wu,
$$

$$
(R- 1)G = J- 1,\quad C+k = t,\quad X+Y = KG,
$$

$$
Y+d = WQ+(R- 2)C,\quad A = X(U+RE+WS),
$$

$$
a = X+J(G+JA),\quad b = Y+J(C+Jg(G+J)),\quad m = a+2b.
$$

Por ejemplo, E007 a E009 afirman $GR+1=G+J$, y E021 calcula $g(G+J)$ usando precisamente ese resultado común. En el regreso, E010 exige un testigo para $R- 2$, que es positivo porque $R>\Theta \ge 16$. Los demás resultados intermedios del prefijo se recuperan mediante sumas o productos positivos.

### Lema 3. Separación de los tres campos

El prefijo da $16<J\le a$. Si $J$ es potencia de dos, la igualdad $a \mathbin{\&}\quad b = 0$ equivale a las tres condiciones

$$
X \mathbin{\&}\quad Y = 0,\quad G \mathbin{\&}\quad C = 0,\quad A \mathbin{\&}\quad (g(G+J)) = 0.
$$

Prueba. Como $K\le \Theta <R$, tenemos $X+Y=KG\le (R- 1)G=J- 1$. Además, $G<J$ y $C<t\le W\le J$. Las dos cifras bajas de cada expansión en base $J$ están comprendidas entre 0 y $J- 1$. Cuando $J$ es potencia de dos, sus bits quedan separados de los de la cifra siguiente. En la parte alta no hace falta ninguna cota. La conjunción se anula exactamente cuando se anula en los tres campos.

Las filas E001 a E033 emplean 38 incógnitas distintas y se descomponen en 16 sumas y 17 productos.

## 5. Las 58 filas finales

Escribimos $T(a,m,J)$ para la existencia de testigos positivos de E034 a E091, fijados únicamente $a,m,J$. Este bloque traduce una condición binaria en ecuaciones aritméticas. Precisamos el resultado que se importa, pues una diferencia de una unidad afectaría al argumento.

### Lema 4. Condición terminal

Para $16<J\le a$ y $b\ge 0$, $T(a,a+2b,J)$ equivale a

$$
2 \mid\quad b,\quad (a- 1) \mathbin{\&}\quad b = 0,\quad J = 2^{j}\quad \text{para algún natural}~ j.
$$

Prueba. La eliminación de 41 testigos auxiliares deja las 17 ecuaciones de `H23.Puerto.Eqs102`. La equivalencia en positivos se demuestra en `E27.Terminal.equiv`. Para apreciar la condición de orden que interviene en el regreso, pongamos $z=y_{15}$ y $v=y_{19}$. La primera ecuación de Pell da $z>1$. Por E046, $v=m y_{20}>1$. La segunda ecuación de Pell da

$$
y_{18}^{2} = (zv)^{2}- v^{2}+1.
$$

Si $v\le z$, el miembro derecho sería menor que $(zv)^{2}$ y mayor que $(zv- 1)^{2}$, pues $2zv- v^{2}>0$. Por tanto $v>z$, como exige el testigo de E079. Los demás despejes se comprueban en el certificado y en el control polinómico adjunto.

El teorema aritmético `Mosaico97.puerto_iff_par` usa índices $s+1$ y $s+2b+1$. Con $s=a- 1$ se obtienen los índices de la tabla y se cumplen $s\ge 2$ y $1<J\le s+1$. El teorema da las tres condiciones enunciadas. Este es el paso `E27.Historico.ajuste`. La prueba completa del resultado aritmético importado se incluye en las fuentes formales.

### De la condición desplazada a la efectiva

Supongamos que se cumple el prefijo y que $J$ es potencia de dos. Al ser divisores de $J$ mayores que 16, $R$ y $W$ son pares. Las igualdades del apartado 4 dan

$$
b \equiv\quad Y \equiv\quad d\quad (\text{mod}~ 2).
$$

Así, la terminal fuerza $d$ par incluso en los índices arbitrarios. Recíprocamente, si $d$ es par, también lo son $Y$ y $b$. De $(R- 1)G=J- 1$ se sigue que $G$ es impar. Puesto que $K$ es impar, $X$ y $a$ lo son. Pasar de $a$ a $a- 1$ cambia solo el bit que $b$ tiene a cero. Por ello, con $d$ par, la terminal equivale a pedir que $J$ sea potencia de dos y que se cumplan las tres condiciones del lema 3.

## 6. Cómo se fija el receptor

La construcción usa la lista de fichas de `E21.Concreta` y los pesos de `E26.Realiza.realiza`. Damos la estructura de las pruebas auxiliares y los datos necesarios para localizar las definiciones exactas. Las transiciones y los pesos de cada columna quedan especificados en el suplemento formal.

### De la emisión a una lista de fichas

La traducción de 213 instrucciones actúa sobre 40 registros. Al incorporar la lectura del dato y la carga de los registros, las dos fases del barrido dan $n=604$ entradas de estado. El alfabeto tiene $\lambda =51$ entradas. Al contar los grupos de fichas de la simulación se obtiene

$$
11 + 2(\lambda +2n\lambda ) + (2\lambda +3n\lambda ) + 4\lambda\quad + 2(\lambda +n\lambda ) = 277\,757.
$$

Aquí se cuenta la longitud de una lista. Un recorrido válido empieza con el borde horizontal neutro. Cada paso consume un color norte, escribe uno sur y transmite su color este al oeste de la posición siguiente. En un recorrido de ancho $w$, la palabra sur vuelve como palabra norte $w$ lugares después. Al final se comprueban tanto el borde horizontal como la primera posición vertical pendiente. `E21.Borde.forma` incorpora esos bordes. `E18.Cinta.techo_iff` y `E21.Universal.cinta` completan el enlace con la aceptación.

### Las cinco constantes

Con $M=2^{19}$, $n_{0}=M- 1$ y $D=2^{23}$, la máscara básica es

$$
K = 7 + D + D^{2} + \ldots\quad + D^{n_{0}}.
$$

Una cifra permitida de $X$ solo puede ocupar bits encendidos de $K$. Tres columnas de pesos $U,E,S$ multiplican, en cada posición, la cifra actual, la anterior y la situada un ancho antes. Se comprueban 42 condiciones locales. Dos fijan la forma de una cifra, dos descartan índices inválidos y dos grupos de 19 verifican los colores horizontales y verticales. La prueba número $r$ lee la posición $rM$ en base $D$. En cada columna, el peso a distancia $j>0$ del centro se almacena multiplicado por ocho.

La justificación del cálculo por columnas controla los acarreos. Si $a_{j}$ suma las tres cifras de los pesos, la contribución máxima en posición $j$ antes del acarreo es $7a_{j}$ más la suma de hasta $n_{0}$ cifras precedentes. Las cotas global y anterior a cada centro son 42 402 024 y 4 444 236. La segunda, incluso con el acarreo entrante acotado por 5, es menor que $D$. Por tanto el acarreo que entra en cada centro es nulo. Las pruebas `E26.Tramos.protege` y `E26.Realiza.logro` justifican este cálculo y la elección conjunta de los pesos.

## 7. Del prefijo a la emisión y regreso

Para una columna $F$ de $42M+1$ cifras, sea $P(F)$ su valor en base $D$, empezando en la posición cero. Las columnas $F_{1},F_{2},F_{3}$ son las del plan de pesos `Plan26`. Con $l=43M$, $\beta =23(n_{0}+l)$ y $L=4\beta +4$, los parámetros son

$$
U = P(F_{1}),\quad E = P(F_{2}),\quad S = 65537+P(F_{3})+D^{l},
$$

$$
\Theta\quad = 2^{L}+2^{\beta +1}- P(\mu ).
$$

La cifra inicial de $\mu $ es 49 152, la del primer centro es $D- 8$ y las de los 41 centros restantes valen 8. Las demás son cero. De las cotas de la construcción resulta $2^{L}<\Theta <2^{L+1}$, con $L=2\,122\,317\,736$. Queda así fijado el tamaño de esta constante sin escribir todos sus dígitos.

### Lema 5. Lectura de un dato cualquiera

Si $\operatorname{Sat}(e,p)$, entonces existe $v$ tal que $ep^{2}=2v$ y $V(v)$.

Prueba. Los lemas 3 y 4 y el argumento de paridad dan el prefijo con las tres conjunciones nulas. Escribamos $R=2^{r}$ y $J=2^{j}$. Como $R- 1$ divide a $J- 1$, al reducir $j$ módulo $r$ se deduce $r \mid\quad j$. Así $J=R^{N}$ y $G=1+R+\ldots +R^{N- 1}$. La suma $X+Y=KG$ se hace sin acarreos. En cada posición las cifras de $X$ y $Y$ se reparten los bits de $K$.

Escribamos $W=R^{w}2^{s}$, con $0\le s<r$. La prueba de alineamiento `E22.Puerto.elimina` fuerza $s=0$. El marcador de la primera semilla, desplazado en $s$ bits, incidiría en una posición prohibida de $R- \Theta $ en la cifra $w$ o en la siguiente. El factor $G+J$ incluye la posición $N$, indispensable cuando $w=N- 1$. La cota $W\le J$ excluye el caso de un desplazamiento no nulo cuando $w=N$.

Con las cifras alineadas, `E22.Armonia.lectura` recupera un recorrido válido y una palabra inicial de bits $f_{j}$. La cifra $j$ de $Y$ para $j<w$ es $4- 2f_{j}$. El lema de transporte `E21.Universal.ida` se aplica a la igualdad de $Y+d$ del apartado 4, con $C<t$ y $C \mathbin{\&}\quad G=0$. Da $d=2v$, donde $v$ es el valor binario de la palabra, leído desde el bit de menor peso. Por `E18.Cinta.techo_iff` la palabra incluye su delimitador y el relleno admitido. La corrección del recorrido y `E21.Universal.cinta` dan $V(v)$. En ningún paso se supuso que $e$ fuera un índice elegido de antemano.

## 8. La relación en todos los índices

### Lema 6. Construcción de testigos

Si $i,r$ son positivos y $\operatorname{Emite}(i,r)$, se cumple $\operatorname{Sat}(2q_{i},r)$.

Prueba. El lector admite $q_{i}r^{2}$. Por `E21.Universal.anchos` se elige una palabra inicial de longitud $w$ tan grande que $R=2^{w+1}$ supera a $\Theta $ y a $2q_{i}r^{2}$. El recorrido proporciona $N$ posiciones. Tomamos $W=R^{w}$, $J=R^{N}$ y $G$ como en el lema 5. Las cifras de las fichas forman $X$ y sus complementos forman $Y=KG- X$. La semilla inicial hace positivos ambos enteros. La primera ficha de copia deja una cifra positiva de $Y$ en la posición $w$, lo que da $Y\ge W$.

El transporte en sentido inverso `E21.Universal.vuelta` proporciona los testigos de la igualdad de $Y+d$ y la condición binaria sobre $C$. Las costuras del recorrido satisfacen la máscara del selector. Se obtiene así el prefijo de `E26.Realiza.caracterizacion`. La paridad de $d$ permite aplicar los lemas 3 y 4 en sentido inverso. Finalmente `E27.Formal.traduce` coloca los testigos en las posiciones de la lista.

### Teorema 7. Imagen completa

Para cualesquiera naturales $e,p$ se tiene

$$
\operatorname{Sat}(e,p)\quad \Leftrightarrow\quad \exists\quad i,r \in\quad P\quad [ \operatorname{Emite}(i,r)\quad \land\quad ep^{2} = 2q_{i}r^{2} ].
$$

Prueba. La necesidad es el lema 5 y la definición de $V$. Para la suficiencia, partimos del caso del lema 6. La igualdad de datos asegura que $e,p$ son positivos. Basta sustituir los parámetros y volver a poner $y_{41}=p^{2}$, pues $y_{43}$ se conserva y ninguna otra fila usa los parámetros ni $y_{41}$. Para $ep=0$, E002 o E003 contradice la positividad de un testigo y el miembro derecho también es falso.

### Demostración del teorema 1

Dado $W$, tomamos la máquina que lo enumera y su código $i=i(M)$. Con $e=2q_{i}$, el teorema 7 y el lema 2 identifican $\operatorname{Sat}(e,p)$ con $\operatorname{Emite}(i,p)$ para cada entrada positiva. Todas las constantes se habían fijado antes de elegir la máquina. La tabla del apéndice contiene 33+58 filas, con 38 sumas y 53 productos. Esto da la cota anunciada.

### Control del número de testigos

El prefijo usa 38 testigos. De los que aparecen en la terminal, solo $y_{4},y_{58},y_{65}$ pertenecen también al prefijo. La terminal añade 25 testigos de $y_{15}$ a $y_{39}$ y 41 de $y_{66}$ a $y_{106}$. De ahí $38+25+41=104$. Al añadir los dos parámetros y las nueve posiciones constantes, la lista utiliza 115 posiciones en total.

## 9. Qué representan las demás secciones

### Corolario 8. Índices y cambios de escala

Si $\operatorname{Sat}_{e}$ es no vacía, existe un único código $i$ que interviene en el teorema 7 a lo largo de toda esa sección. Fijada una entrada admitida $p$ y su lectura $(i,r)$, para todo entero positivo $s$ se tiene

$$
\operatorname{Sat}(e,s)\quad \Leftrightarrow\quad \exists\quad t \in\quad P\quad [ \operatorname{Emite}(i,t)\quad \land\quad rs = tp ].
$$

En particular, toda sección de índice impar es vacía.

Prueba. Comparemos las identidades $ep^{2}=2q_{i}r^{2}$ y $es^{2}=2q_{j}t^{2}$. Al eliminar $e$ queda $q_{i}(rs)^{2}=q_{j}(tp)^{2}$. El lema 2 da $i=j$ y $rs=tp$. Recíprocamente, esa relación lineal y la primera identidad dan la segunda, de modo que se aplica el teorema 7.

Para $i>0$, el factor $B_{i}$ es par y $q_{i}$ es impar. En $ep^{2}=2q_{i}r^{2}$ el exponente del primo 2 en $e$ debe ser impar. En particular, $e$ es par. También se obtiene esta última propiedad reduciendo $r/p$ a términos coprimos, como en `E28.Unicidad.reduce` y `E28.Unicidad.par`.

### Ejemplo y límites del enunciado

Para $i,k$ positivos, la sección de índice $2q_{i}k^{2}$ contiene exactamente a los $s$ para los cuales el programa $i$ emite $ks$. En efecto, basta aplicar el lema 2 a $q_{i}(ks)^{2}=q_{j}t^{2}$. En particular, la duplicación del argumento corresponde a multiplicar por cuatro el índice canónico. El ejemplo se aplica aun si la sección resulta vacía. Para el código de prueba 29880, `E27.Resultado.positivo` certifica que la entrada 1 pertenece a su sección canónica. `E27.Resultado.vacio` certifica que la sección de índice $2q_{1}=10$ es vacía.

Los índices explícitos crecen rápidamente. Incluso con $p$ pequeño, la verificación ordinaria de una igualdad con estos enteros puede ser muy costosa. La prueba da una existencia uniforme con constantes arbitrariamente grandes permitidas como posiciones gratuitas. Quedan fuera de su alcance el tiempo de decisión, una reducción del número mínimo de variables o del grado de un solo polinomio, así como la optimalidad de 91.

Las definiciones de las constantes se dan mediante expresiones finitas. La lista de filas es computable. El sistema `E27.Resultado.mosaico`, que incluye las constantes, se declara `noncomputable`. La constante $\Theta $ ocupa 2 122 317 737 bits. Se demuestra la cota sin expandir ese entero y queda abierta la cuestión de la viabilidad práctica.

## 10. Cómo se comprueba un certificado

Dadas las constantes, los parámetros y los 104 testigos positivos, se puede evaluar cada miembro izquierdo en el orden del apéndice y comparar su valor con el de la posición derecha. Todas las posiciones tienen ya un valor. Si dos filas terminan en la misma posición, ambas comparaciones son obligatorias.

El recorrido completo ejecuta 38 sumas, 53 productos y 91 comparaciones de igualdad. Solo las dos primeras cantidades intervienen en el coste aritmético del apartado 1. `E29.presupuesto` cuenta las operaciones del recorrido y `E29.certificado` identifica la existencia de una asignación aceptada con $\operatorname{Sat}(e,p)$. Este recuento se refiere al plan de evaluación y es independiente de la estrategia que emplee un compilador para detectar un fallo.

### Corolario 9. Códigos de teoremas

Sea $D(p,d)$ la relación «$d$ es una derivación de la fórmula de código $p$». Suponemos que una máquina del apartado 2 enumera exactamente los códigos positivos que admiten alguna derivación. Hay un índice positivo $e$, fijo para la teoría y su codificación, tal que para todo $p$ positivo

$$
(\exists\quad d\quad D(p,d))\quad \Leftrightarrow\quad \operatorname{Sat}(e,p).
$$

Si se dispone además de un generador efectivo y total $g$ que emite exactamente los pares válidos $(p,d)$, admitiendo pasos en silencio, la aceptación garantiza que se puede encontrar una derivación por búsqueda.

Prueba. Aplicamos el teorema 1 al conjunto de códigos enumerados. Para la segunda parte, examinamos las emisiones de $g$ en los tiempos menores que $k$. Si se encuentra el código pedido, se devuelve la derivación que lo acompaña. Si el par aparece en el tiempo $t$, el examen con $k=t+1$ lo detecta al recorrer los tiempos en orden descendente. Basta incrementar $k$ hasta obtener una respuesta.

`E29.paraTeoria` y `E29.recuperacion` formalizan las implicaciones bajo las hipótesis indicadas. La presentación de una teoría concreta, la efectividad de su generador y el tiempo de búsqueda quedan fuera del recuento. El argumento usa el certificado para garantizar que la búsqueda termina. No proporciona una lectura directa de la derivación en las 104 coordenadas.

## 11. El alcance de los números 100 y 91

### Dos pasajes de Jones

Jones [1, p. 862] habla de comprobar una solución de un sistema con cien operaciones. En [2, p. 553] describe el coste en términos de evaluación y remite a una modificación de su propio teorema 3 [2, p. 552]. La cifra anterior de 243 procede de [4]. En ambos artículos el teorema 5 interpreta el cálculo para códigos de teoremas. El corolario 9 recoge aquí esa aplicación, con sus hipótesis explícitas.

La lista de 37 relaciones del apartado 5 de [2] pertenece a otra construcción. Una dificultad en esa lista afectaría al argumento que la utiliza. Haría falta un argumento adicional para trasladarla al cálculo de cien operaciones. Tampoco se deducen de esos pasajes todas las reglas de cómputo necesarias para identificar ambos modelos de coste.

### Comparación con la lista explícita de cien operaciones

En la presentación de [3], 28 de las 128 igualdades identifican posiciones de testigos. Si identificamos esas posiciones, una solución induce un valor por clase. A la inversa, al asignar a cada posición el valor de su clase se satisfacen las 28 igualdades. Las otras cien conservan cada una su operación. El suplemento da el cálculo de las clases y permite repetirlo con los datos de [3].

Con las constantes disponibles y las comparaciones gratuitas, los recuentos de las dos listas son

$$
44 + 56 = 100,\quad 38 + 53 = 91.
$$

La diferencia es de nueve operaciones. Cambian la codificación del programa y las constantes. El teorema 1 establece una cota superior en el modelo definido aquí. No establece un mínimo ni una prioridad bibliográfica.

### Una ecuación en lugar de una lista

Sobre los enteros, la suma de los cuadrados de las diferencias entre los dos miembros se anula exactamente cuando se satisfacen todas las filas. Si se admite la resta a coste unitario, una evaluación directa usa 91 operaciones originales, 91 restas, 91 cuadrados y 90 sumas, en total 363 operaciones. Es el coste de esa conversión concreta. El número 91 se refiere a comprobar el sistema.

## 12. Evidencia formal y referencias

El paquete contiene 153 módulos para Lean 4.36.0 y 501 consultas de axiomas. La guía de reproducción figura en `README.md`.

### Correspondencia con las fuentes

**Teorema 1   ·   Resultado27.lean y Especificacion28.lean**

La lista de `Coste27` es el objeto contado y verificado. `E28.especificacion` explicita el dominio del testigo, las filas individuales, el rango de sus posiciones y los cuantificadores sobre máquinas y tiempos.

**Lemas 2 a 6   ·   Pareja15, Salida26, Terminal27, Historico27 y Realiza26**

Los lemas de lectura utilizan `Puerto22`, `Armonia22` y `Universal21`. `Mapa27` demuestra en ambos sentidos que el sistema escrito con variables y la lista numérica definen el mismo predicado. El control adicional `audita28.py` elimina 63 incógnitas y compara las 28 ecuaciones que quedan mediante aritmética polinómica exacta.

**Teorema 7 y corolario 8   ·   Especificacion28, Unicidad28 y Cierre28**

`E28.imagenTotal` no impone hipótesis sobre los parámetros. `E28.clasifica`, `E28.vaciaImpar` y `E28.dilata` hacen explícitas sus consecuencias. `Edicion29` y `Verificador29` tratan la tabla y el corolario 9. `Canal32` prueba las restricciones del apartado 3 bajo las hipótesis de secciones indicadas.

### Verificación del apéndice

`Apendice32` escribe las 91 igualdades como una conjunción. `E32.Apendice.concreto` la relaciona con cada máquina. `E32.Apendice.completa` demuestra el teorema 7 sobre esa misma conjunción. `E32.Apendice.bits` acota estrictamente la constante $\Theta $. En el vector de testigos, contando desde cero, $y_{j}$ ocupa el lugar $j- 2$ si $j<42$ y $j- 3$ si $j>42$.

### Referencias

[1] J. P. Jones. Undecidable Diophantine equations. Bulletin of the American Mathematical Society (New Series) 3, n.º 2 (1980), 859–862. DOI 10.1090/S0273-0979-1980-14832-6.

[2] J. P. Jones. Universal Diophantine equation. The Journal of Symbolic Logic 47, n.º 3 (1982), 549–571. DOI 10.2307/2273588.

[3] A. Peña. Un verificador diofántico universal de cien operaciones aritméticas mediante mosaicos. Prepublicación, aiXiv 2612.01861, 2026. https://aixiv.online/abs/2612.01861

[4] J. P. Jones. Three universal representations of recursively enumerable sets. The Journal of Symbolic Logic 43, n.º 2 (1978), 335–351. DOI 10.2307/2272832.

### Nota de elaboración

Trabajo preparado con asistencia de OpenAI Codex en la construcción de pruebas, programación, revisión interna y redacción. El cotejo algebraico y la revisión adicional del apéndice se realizaron por separado en el mismo entorno. Versión previa a la evaluación externa.

## Apéndice. Las 91 ecuaciones

Las ecuaciones se satisfacen simultáneamente. Los parámetros son $e,p$ y los testigos son $y_2,\ldots,y_{106}$ salvo $y_{42}$. Se conservan los nombres de las variables de la edición anterior.

| Fila | Ecuación |
|---|---|
| E001 | $\Theta+y_{5}=y_{2}$ |
| E002 | $p\cdot p=y_{41}$ |
| E003 | $e\cdot y_{41}=y_{43}$ |
| E004 | $y_{43}+y_{6}=y_{2}$ |
| E005 | $y_{2}\cdot y_{7}=y_{3}$ |
| E006 | $y_{3}\cdot y_{8}=y_{4}$ |
| E007 | $y_{9}\cdot y_{2}=y_{44}$ |
| E008 | $y_{44}+1=y_{45}$ |
| E009 | $y_{9}+y_{4}=y_{45}$ |
| E010 | $2+y_{46}=y_{2}$ |
| E011 | $y_{46}\cdot y_{10}=y_{47}$ |
| E012 | $y_{13}+y_{43}=y_{48}$ |
| E013 | $y_{10}+y_{11}=y_{7}$ |
| E014 | $y_{12}+y_{13}=y_{49}$ |
| E015 | $K\cdot y_{9}=y_{49}$ |
| E016 | $y_{3}\cdot S=y_{50}$ |
| E017 | $y_{2}\cdot E=y_{51}$ |
| E018 | $U+y_{51}=y_{52}$ |
| E019 | $y_{52}+y_{50}=y_{53}$ |
| E020 | $y_{12}\cdot y_{53}=y_{14}$ |
| E021 | $y_{5}\cdot y_{45}=y_{54}$ |
| E022 | $y_{4}\cdot y_{14}=y_{55}$ |
| E023 | $y_{55}+y_{9}=y_{56}$ |
| E024 | $y_{4}\cdot y_{56}=y_{57}$ |
| E025 | $y_{57}+y_{12}=y_{58}$ |
| E026 | $y_{4}\cdot y_{54}=y_{59}$ |
| E027 | $y_{59}+y_{10}=y_{60}$ |
| E028 | $y_{4}\cdot y_{60}=y_{61}$ |
| E029 | $y_{61}+y_{13}=y_{62}$ |
| E030 | $y_{3}\cdot y_{40}=y_{63}$ |
| E031 | $y_{63}+y_{47}=y_{48}$ |
| E032 | $2\cdot y_{62}=y_{64}$ |
| E033 | $y_{58}+y_{64}=y_{65}$ |
| E034 | $2+y_{65}=y_{66}$ |
| E035 | $y_{65}\cdot y_{66}=y_{67}$ |
| E036 | $y_{15}\cdot y_{15}=y_{68}$ |
| E037 | $y_{16}\cdot y_{16}=y_{69}$ |
| E038 | $y_{67}\cdot y_{69}=y_{70}$ |
| E039 | $y_{4}\cdot y_{17}=y_{71}$ |
| E040 | $y_{65}\cdot y_{71}=y_{16}$ |
| E041 | $1+y_{70}=y_{68}$ |
| E042 | $y_{18}\cdot y_{18}=y_{72}$ |
| E043 | $y_{19}\cdot y_{19}=y_{73}$ |
| E044 | $y_{70}\cdot y_{73}=y_{74}$ |
| E045 | $1+y_{74}=y_{72}$ |
| E046 | $y_{65}\cdot y_{20}=y_{19}$ |
| E047 | $y_{15}+y_{19}=y_{75}$ |
| E048 | $y_{75}\cdot y_{75}=y_{76}$ |
| E049 | $1+y_{77}=y_{76}$ |
| E050 | $y_{21}\cdot y_{21}=y_{78}$ |
| E051 | $y_{22}\cdot y_{22}=y_{79}$ |
| E052 | $y_{77}\cdot y_{79}=y_{80}$ |
| E053 | $1+y_{80}=y_{78}$ |
| E054 | $y_{19}\cdot y_{23}=y_{22}$ |
| E055 | $y_{24}\cdot y_{24}=y_{81}$ |
| E056 | $y_{25}\cdot y_{25}=y_{82}$ |
| E057 | $y_{77}\cdot y_{82}=y_{83}$ |
| E058 | $1+y_{83}=y_{81}$ |
| E059 | $1+y_{84}=y_{75}$ |
| E060 | $y_{84}\cdot y_{83}=y_{85}$ |
| E061 | $2+y_{86}=y_{85}$ |
| E062 | $y_{85}\cdot y_{86}=y_{87}$ |
| E063 | $y_{26}\cdot y_{26}=y_{88}$ |
| E064 | $y_{27}\cdot y_{27}=y_{89}$ |
| E065 | $y_{87}\cdot y_{89}=y_{90}$ |
| E066 | $1+y_{90}=y_{88}$ |
| E067 | $y_{79}\cdot y_{28}=y_{25}$ |
| E068 | $y_{24}\cdot y_{29}=y_{91}$ |
| E069 | $y_{91}+y_{22}=y_{27}$ |
| E070 | $y_{22}\cdot y_{30}=y_{92}$ |
| E071 | $y_{65}+y_{92}=y_{27}$ |
| E072 | $y_{31}\cdot y_{31}=y_{93}$ |
| E073 | $y_{32}\cdot y_{32}=y_{94}$ |
| E074 | $y_{77}\cdot y_{94}=y_{95}$ |
| E075 | $1+y_{95}=y_{93}$ |
| E076 | $y_{65}\cdot y_{33}=y_{96}$ |
| E077 | $y_{58}+y_{96}=y_{32}$ |
| E078 | $y_{32}+y_{34}=y_{21}$ |
| E079 | $y_{15}+y_{97}=y_{19}$ |
| E080 | $y_{97}\cdot y_{97}=y_{98}$ |
| E081 | $y_{98}+y_{99}=y_{77}$ |
| E082 | $y_{97}\cdot y_{32}=y_{100}$ |
| E083 | $y_{100}+y_{101}=y_{31}$ |
| E084 | $y_{99}\cdot y_{36}=y_{102}$ |
| E085 | $y_{4}\cdot y_{35}=y_{103}$ |
| E086 | $y_{102}+y_{103}=y_{101}$ |
| E087 | $4\cdot y_{37}=y_{104}$ |
| E088 | $3+y_{105}=y_{104}$ |
| E089 | $y_{105}\cdot y_{103}=y_{106}$ |
| E090 | $y_{106}+y_{38}=y_{99}$ |
| E091 | $y_{38}+y_{39}=y_{103}$ |
