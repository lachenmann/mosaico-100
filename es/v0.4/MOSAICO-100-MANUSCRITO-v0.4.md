# Un verificador diofántico universal de cien operaciones aritméticas mediante mosaicos

Versión de trabajo 0.4 · 27 de noviembre de 2026

## Resumen

Presentamos un sistema diofántico fijo que representa la relación de emisión de una máquina de registros con numeración explícita. Para cualesquiera enteros positivos $e,p$, el programa de código $e$ emite $p$ si y sólo si existe una asignación de 45 testigos positivos que satisface 28 igualdades. La evaluación de sus dos lados, con reutilización de resultados, utiliza 28 sumas, 16 restas y 56 multiplicaciones. Construimos además una presentación equivalente con 145 testigos positivos y 128 igualdades, cuya comprobación utiliza exactamente 44 sumas y 56 multiplicaciones, sin restas ni reutilización de resultados calculados entre ecuaciones. La construcción codifica ejecuciones mediante una tabla fija de 1.289 fichas; un producto entero comprueba la selección y las adyacencias, y un sistema basado en ecuaciones de Pell impone una escala potencia de dos y restricciones de soporte binario. La equivalencia con emisión, el enlace con los artefactos físicos y el recuento aritmético cuentan con certificados Lean. Un corolario extiende esta representación a la demostrabilidad en cálculos finitarios efectivamente presentados; su compilador general conserva una justificación matemática escrita fuera del kernel. La cota se refiere al modelo declarado, con constantes enteras fijas de tamaño arbitrario como hojas gratuitas. No se establece la misma cota si se cobra su construcción ni se identifica este contrato con todos los detalles del usado históricamente por Jones. No se establece optimalidad ni prioridad histórica de las técnicas empleadas.

**Palabras clave:** representación diofántica universal; complejidad aritmética; máquinas de registros; mosaicos; ecuaciones de Pell; certificación formal.

## 1. Introducción

Jones anunció una cota de cien operaciones aritméticas para comprobar soluciones de un sistema diofántico universal [2, p. 862]. Mediante la enumerabilidad efectiva de los teoremas de una teoría axiomatizable, interpretó esta cota como la existencia de certificados aritméticos de proposiciones demostrables. El desarrollo posterior [3] trata también esta medida, junto al número de incógnitas y el grado.

Una cota de este tipo plantea dos problemas distintos: construir una representación universal y justificar el presupuesto concreto de su verificador. La universalidad exige corrección y completitud para una numeración fijada; el recuento exige identificar qué operaciones se realizan sobre una asignación suministrada. Una equivalencia diofántica abstracta no preserva automáticamente el número de operaciones de una representación concreta.

Este trabajo presenta una realización explícita de ese presupuesto. Se especifican la máquina de entrada, las constantes, el sistema, sus operaciones y las comparaciones finales. El certificado formal relaciona esos mismos datos con una semántica de emisión definida independientemente. La construcción no se presenta como una reconstrucción del sistema histórico de Jones, ni utiliza su cota como premisa de la prueba de emisión.

El camino de la demostración es el siguiente. Una ejecución finita se transforma en una sucesión de fichas con coincidencias de colores. La sucesión se empaqueta en un entero; tres bandas de un único producto comprueban selección y adyacencia. Las restricciones binarias necesarias se agrupan y se expresan mediante relaciones polinómicas de Pell. Una igualdad de residuo vincula la primera fila con los parámetros originales. Finalmente, una normalización por variables intermedias elimina las restas sin elevar el coste aritmético.

El resultado principal se refiere a sistemas y al coste aritmético unitario de comprobar una asignación. No se obtiene una decisión total de demostrabilidad, una cota del tiempo de búsqueda de certificados ni una cota de cien operaciones de bits. Tampoco se sostiene que la conversión del sistema en un único polinomio preserve ese presupuesto.

## 2. Semántica y convención de coste

### 2.1. Programas y emisión

Una instrucción pertenece a uno de cuatro tipos:

| Instrucción | Efecto |
|---|---|
| $\mathrm{HALT}$ | Detenerse sin emitir. |
| $\mathrm{INC}(r,j)$ | Incrementar $R_r$ y saltar a $j$. |
| $\mathrm{DEC}(r,u,v)$ | Si $R_r=0$, saltar a $u$; en otro caso, decrementar $R_r$ y saltar a $v$. |
| $\mathrm{OUT}(r,j)$ | Emitir $R_r$ si es positivo y saltar a $j$; si vale cero, sólo saltar. |

Los registros contienen naturales y son inicialmente nulos. El contador inicial es cero. Una lista de $n\ge1$ instrucciones se codifica escribiendo el campo unario $1^n0$ y, a continuación, los campos de cada instrucción. Los opcodes son $0,1,2,3$ y cada campo natural $a$ se escribe $1^a0$. Todos los destinos deben ser menores que $n$ y no se admite texto sobrante.

La palabra completa se transporta a un entero anteponiendo un uno a su escritura binaria. Esta convención conserva la palabra vacía y los ceros iniciales. La decodificación es total como procedimiento que devuelve una lista válida o un fallo.

Escribimos $\operatorname{Emite}(e,p)$ cuando una transición alcanzable del programa decodificado de $e$ emite $p$. Para un código inválido, el predicado es falso. En particular, visitar un registro cuyo contenido sea $p$ no constituye por sí solo una emisión.

### 2.2. Verificadores aritméticos

Un verificador consta de hojas —parámetros, testigos y constantes enteras fijas—, un grafo acíclico dirigido de operaciones binarias y una lista de pares de hilos que deben tener valores iguales. Cada puerta calcula una suma, una diferencia ordenada o un producto en $\mathbb Z$. Una puerta tiene coste uno, incluso si calcula un cuadrado o multiplica por una constante. Un valor calculado puede reutilizarse.

Las constantes y las listas se fijan antes de elegir las entradas. La cuantificación existencial restringe los testigos a $\mathbb N_{>0}$. La lectura de hojas, las comparaciones de igualdad y el dominio se declaran separadamente del presupuesto aritmético. No se dispone de divisiones, potencias de exponente variable, accesos a bits o búsquedas como primitivas del verificador.

El presupuesto cuenta operaciones aritméticas de un verificador explícito; no expresa un mínimo. Las doce constantes pueden tener cualquier tamaño finito; $\Theta$ tiene 170.149 bits. No se cobra su construcción o lectura, ni se acota el tamaño de parámetros y testigos. El sistema original utiliza cien puertas con reutilización; expandir cada ocurrencia en árboles da 232 operaciones, y compartir sólo dentro de cada igualdad da 191. La presentación AM utiliza cien operaciones sin compartir resultados calculados entre ecuaciones.

Usaremos $a\mathbin{\&}b$ para la intersección de los soportes binarios de dos naturales. Este símbolo aparece en las pruebas que interpretan las ecuaciones; no designa una operación primitiva del circuito.

### 2.3. Notación y ámbitos

| Símbolo | Ámbito y significado |
|---|---|
| $e,p$ | Parámetros: código de programa y valor emitido. |
| $q=1289$, $M=461$, $D=2^{22}$ | Tabla fija: número de fichas, cota de colores y base de campos. |
| $R,W,J$; $w,N$ | Radio y potencias exteriores $W=R^w$, $J=R^N$. |
| $d=(e+p)^2+e$, $c$ | Dato inicial y testigo de transporte de §5.3. |
| $H_o$ | Máscara exterior $K_o(G+J)$. |
| $t,u$ en el apéndice A | Cocientes exteriores $Rt=W$, $Wu=J$. |
| $t=s_0$, $Y=s_4$, $B=2t$, $s=t+Y$ | Notación local del puerto de Pell en §6 y S2. |
| $n=L$, $m=L+2P$, $a=L-1$, $b=P$ | Parámetros e índices locales de S2. |
| $H$ en S2 | Resto de margen: $\mu-(4z_{26}-3)T$; distinto de $H_o$. |
| $q$ como cociente en un lema local | No designa el número de fichas; prevalece la definición del lema. |

## 3. Enunciados principales

**Teorema 1 — MOSAICO-100.** Existe un sistema fijo $M(e,p,z)$ de 28 igualdades, con 45 testigos positivos y doce constantes positivas, tal que

$$
\forall e,p>0,\qquad
\operatorname{Emite}(e,p)
\iff
\exists z\in\mathbb N_{>0}^{45}\ M(e,p,z).
$$

Una misma asignación $z$ satisface simultáneamente las 28 igualdades. El verificador físico del sistema utiliza exactamente 28 sumas, 16 restas y 56 productos, en total cien operaciones.

**Teorema 2 — Presentación positiva AM.** Existe un sistema fijo $M_{\mathrm{AM}}(e,p,w)$ con 145 testigos positivos y 128 igualdades tal que

$$
\forall e,p>0,\qquad
\operatorname{Emite}(e,p)
\iff
\exists w\in\mathbb N_{>0}^{145}\ M_{\mathrm{AM}}(e,p,w).
$$

Cien de sus igualdades son de la forma $a+b=c$ o $ab=c$, donde cada letra denota una hoja suministrada; las otras 28 comparan dos hojas. El verificador descrito utiliza exactamente 44 sumas y 56 productos para comprobar una asignación. No se necesita compartir resultados aritméticos calculados entre dos igualdades.

Las coordenadas declaradas no pretenden ser mínimas: cuatro de las 45 originales son libres y se pueden fijar en uno. Conservamos la parametrización del artefacto certificado para mantener su correspondencia literal.

Las 28 igualdades, los doce enteros constantes y la lista de cien puertas se dan en los apéndices A–C. El apéndice D contiene las cien relaciones AM y sus comparaciones. Los lemas de simulación y de Pell utilizados en la prueba se desarrollan en los suplementos matemáticos enlazados al final. S6 identifica las hipótesis de cada enlace, sus declaraciones formales y los tramos todavía externos al kernel.

## 4. De una emisión a un mosaico finito

### 4.1. Intérprete y palabra de entrada

Una ROM fija de 226 instrucciones y 40 registros reconoce la relación de emisión. Sus primeras 213 instrucciones reciben $e,p$ y aceptan precisamente cuando el programa público emite $p$. La memoria de registros públicos sin cota de índices se representa por pilas: la pila vacía vale cero y anteponer $v$ a una pila $s$ se codifica como $2^v(2s+1)$. La inversión se obtiene retirando factores dos y después el bit impar. Estas operaciones se implementan por bucles de incrementos y decrementos, no por primitivas del verificador.

Las trece instrucciones restantes forman un prólogo que recupera $e,p$ desde

$$d=(e+p)^2+e.$$

En efecto, $\lfloor\sqrt d\rfloor=e+p$, pues $0<e<2(e+p)+1$; el resto respecto de $(e+p)^2$ es $e$. Un barrido por cuadrados sucesivos realiza la recuperación. La evaluación de $d$ sí se cobra al DAG: una suma, un cuadrado y una suma.

La demostración de la ROM comprueba formato completo, destinos y final exacto del código antes de simular la instrucción seleccionada. Así, un error sintáctico posterior al contador actual no puede generar una aceptación espuria. La rutina de salida compara el valor emitido con $p>0$ y distingue una salida de una simple coincidencia en memoria.

### 4.2. Fichas y fronteras

Una ficha es una cuádrupla $(o,e',n,s)$ de colores oeste, este, norte y sur. Una fila representa los 40 registros mediante grupos no vacíos de bits, con marcas para los inicios de registro y una cabecera que contiene el contador de programa. Los estados horizontales controlan copia, acarreo, préstamo, sondeo de cero y borrado. El préstamo o el acarreo pendiente no pueden atravesar una marca de registro: esto excluye decrementos de cero y desbordamientos dentro de un grupo de ancho fijado.

La tabla de transiciones y de inicialización tiene 1.287 fichas. Se anteponen

$$(0,0,0,460),\qquad(0,0,0,461),$$

y en la tabla antigua se cambia el norte $n$ por $460+n$ cuando $n\in\{0,1\}$. Resultan $q=1289$ fichas de colores como máximo $M=461$. Las dos fichas nuevas tienen índices cero y uno, y representan los bits de la entrada.

Un mosaico se lee como una lista de $N$ sitios de ancho $w$, con $0<w\le N$. Cada oeste coincide con el este anterior y cada norte, desde el sitio $w$, con el sur de $w$ sitios antes. El techo es cero. Se exigen además este cero en $N-1$ y sur cero en $N-w$. No se presupone que $w$ divida a $N$.

**Lema 3 — Simulación finita.** Un mosaico de esa tabla cuyo prefijo semilla representa $d$ determina una ejecución aceptante del intérprete. Recíprocamente, de una emisión de $p$ por $e$ se obtiene uno con $N>w$ y un bit alto libre en la palabra inicial.

**Demostración.** Bajo techo cero sólo caben las dos semillas. Considérese, después de la fila inicial, la primera reaparición de una semilla, o el final si no reaparece. El oeste y el norte de esa semilla —o las dos condiciones finales— proporcionan las fronteras de un prefijo de la tabla antigua. En las filas ordinarias, la coincidencia de colores fuerza los barridos del transductor. El único borrado capaz de producir el borde terminal comienza en el estado de aceptación. Un cierre prematuro de fila o una última fila incompleta no permite terminar antes de aceptar. Esto da la dirección de lectura incluso para mosaicos con semillas posteriores.

Para la vuelta, una ejecución hasta la emisión es finita. Elíjanse grupos suficientemente anchos para todos los valores que aparecen, con un bit alto cero en la entrada. Las fichas de inicialización, de transición y una fila completa de borrado construyen el mosaico. Anteponer las semillas introduce el dato $d$. Los invariantes de cada rutina y las reglas exhaustivas de fichas figuran en el suplemento S1. $\square$

## 5. Codificación aritmética del mosaico

### 5.1. Constantes y selección

Fijemos

$$D=2^{22},\qquad q=1289,\qquad M=461,\qquad\Theta=D^{6q},$$

$$K=\sum_{j=0}^{q-1}D^j,\qquad h_k=(2k+1)q-1\quad(k=0,1,2).$$

Para la ficha $j$, escribamos $(o_j,e'_j,n_j,s_j)$. Definimos

$$
\begin{aligned}
C_0&=\sum_{j<q}\left(D^{h_0-j}+(M-o_j)D^{h_1-j}+(M-n_j)D^{h_2-j}\right),\\
C_E&=\sum_{j<q}e'_jD^{h_1-j},\qquad
C_S=\sum_{j<q}s_jD^{h_2-j},\\
K_o&=(D-1)(D^{h_0}+D^{h_1}+D^{h_2}),\\
K_t&=D^{h_0}+M(D^{h_1}+D^{h_2}).
\end{aligned}
$$

Son enteros fijos, independientes de $e,p$ y de la duración de la ejecución. La mayor constante, $\Theta$, requiere 170.149 bits. Su magnitud se declara, aunque la carga de constantes no se cobre en el modelo unitario.

Para un radio $R$ y dimensiones $W,J$, los testigos $G_w,G$ satisfacen

$$(R-1)G_w=W-1,\qquad(R-1)G=J-1.$$

Más adelante se deducirá $W=R^w$ y $J=R^N$. Un selector se representa entonces como

$$X=\sum_{i<N}D^{j_i}R^i.$$

Una vez obtenidos $R$ y $J$ como potencias de dos, la igualdad $X+X_b=KG$, junto con $X\mathbin{\&}X_b=0$, limita las posiciones disponibles a las potencias $D^j$ de cada sitio. En este punto todavía podría haber varias seleccionadas; el producto siguiente impone unicidad.

### 5.2. Tres bandas en un producto

Consideremos

$$\mathcal Y=X(C_0+RC_E+WC_S),\qquad H_o=K_o(G+J).$$

Multiplicar por $R$ desplaza un sitio y multiplicar por $W=R^w$ desplaza una fila. Los centros de las tres bandas del producto comprueban, respectivamente, el número de fichas seleccionadas, el enlace horizontal y el enlace vertical.

**Lema 4 — Lectura del producto.** Supónganse $R$ potencia de dos, $R>\Theta$, $W=R^w$, $J=R^N$, $1\le w\le N$, las dos series geométricas, $A\ge0$ y un selector de la forma $X=\sum_{i<N}(\sum_{j\in S_i}D^j)R^i$ con $S_i\subseteq\{0,\ldots,q-1\}$. Las condiciones

$$\mathcal Y=K_tG+A,\qquad A\mathbin{\&}H_o=0$$

imponen una única ficha por sitio y las coincidencias y fronteras del lema 3.

**Demostración.** En cada banda, una selección de índice $l$ multiplicada por el término de tabla $j$ cae en la posición $h_k+l-j$. En el centro $h_k$ sólo contribuye $l=j$. Los coeficientes posibles están acotados por $q$ o $2qM$, y

$$2qM=1188458<4194304=D.$$

Las tres bandas no se solapan; su mayor exponente es $6q-2$. El valor de un sitio es menor que $D^{6q-1}<R$, de modo que tampoco hay acarreo entre sitios.

La máscara $H_o$ observa los tres centros de los sitios $0,\ldots,N$. Para $i<N$, el primer centro debe valer uno, por lo que existe una única ficha $j_i$. Los otros dos exigen

$$M-o_{j_i}+e'_{j_{i-1}}=M,\qquad
M-n_{j_i}+s_{j_{i-w}}=M,$$

con contribución anterior cero en las fronteras iniciales. En $i=N$ no hay selección actual; los centros deben valer cero y fuerzan $e'_{j_{N-1}}=0$ y $s_{j_{N-w}}=0$. Las mismas igualdades verifican la vuelta para una sucesión válida. $\square$

### 5.3. El enlace con la entrada

Esta lectura se aplica después de establecer en §7.1 las cotas exteriores, en particular $2c<W$, y la escala potencia de dos. E02 da además $d<R$, y $R>\Theta$ implica $D\le R-1$. Estas cotas justifican leer la cifra inicial y usar la unicidad del resto. Aquí se explica el mecanismo del residuo; no se usan esas cotas como premisas todavía no demostradas de la escala.

Las ecuaciones exteriores incluyen

$$I=d+(R-2)c,\qquad I+I_b=G_w,$$

$$X=WQ+G_w+(D-1)I.$$

Como los primeros índices son $f_i\in\{0,1\}$, el resto del selector módulo $W$ es

$$G_w+(D-1)\sum_{i<w}f_iR^i.$$

Ambas expresiones candidatas a resto pertenecen a $[0,W-1]$: $I<G_w$ y $DG_w\le(R-1)G_w=W-1$. Por unicidad del resto,

$$I=\sum_{i<w}f_iR^i.$$

La disjunción $(2c)\mathbin{\&}G_w=0$ hace pares las cifras de $2c$ en base $R$. Escribiendo $c=\sum c_iR^i$, la identidad $d+Rc=I+2c$ produce

$$d=f_0+2c_0,\qquad c_{i-1}=f_i+2c_i\ (1\le i<w),\qquad c_{w-1}=0.$$

La sustitución sucesiva da $d=\sum_{i<w}f_i2^i$. Esta igualdad vincula el mosaico con los dos parámetros suministrados; la sola condición $I+I_b=G_w$ no sería suficiente.

## 6. Relaciones de Pell, escala y disjunción binaria

Las tres disjunciones de la construcción se agrupan en

$$L=G_w+J(X+JA),\qquad P=2c+J(X_b+JH_o).$$

Las últimas diecisiete igualdades del apéndice A constituyen el sistema de Pell, con parámetros $n=L$, $m=L+2P$ y $J$. El suplemento S2 da su prueba aritmética por descenso, congruencias y estimaciones de coeficientes.

**Lema 5 — Sistema de Pell.** Sean $L,P,J$ enteros con $L\ge3$, $P>0$ y $1<J\le L$. Considérense las igualdades E12–E28 con $n=L$ y $m=L+2P$, y sus 29 coordenadas internas estrictamente positivas. Entonces:

Existen esas coordenadas si y sólo si $J$ es potencia de dos, $(L-1)\mathbin{\&}P=0$ y $P$ es par.

La necesidad adicional de paridad se prueba en S2, P5: para $P$ impar el primer término omitido es positivo y domina la cola, mientras los márgenes fuerzan un error no positivo. Esta precisión pertenece a la prueba escrita; los terminales Lean citados mantienen su lectura sin hipótesis de paridad y su construcción bajo paridad.

La condición $L\ge3$ permite aplicar la dirección constructiva formalizada con $a=L-1\ge2$. En el sistema exterior se cumple incluso $L>J\ge R>\Theta>4$. No se utiliza la paridad de $P$ antes de obtener la escala en la dirección de lectura. La prueba completa y la correspondencia con sus tipos formales están en S2 y S6.

Describimos los pasos que explican simultáneamente la función y el coste del sistema. En esta sección, $t=s_0$ es la base local de Pell; no es el cociente exterior denominado $t$ en el apéndice A. Para $t\ge2$, sean $X_i(t),Y_i(t)$ las coordenadas de

$$(t+\sqrt{t^2-1})^i.$$

El descenso por multiplicación con $(t,-1)$ clasifica las soluciones positivas de la norma. Las congruencias y divisibilidades de estas sucesiones permiten fijar un punto de índice largo $m$ y un punto corto de índice $n$; el ancla que realiza esta selección se desarrolla en S2, P1–P3.

Pongamos $B=2t$, $a=n-1$, $b=P$ y $\nu=m-1=a+2b$. El punto largo aporta $Y=Y_{\nu+1}(t)$, cuya expansión es

$$Y=\sum_{j=0}^{\lfloor\nu/2\rfloor}(-1)^j\binom{\nu-j}{j}B^{\nu-2j}.$$

Los parámetros de la guarda hacen $B$ suficientemente grande para aislar coeficientes y restos. En base $s=t+Y$, la combinación

$$S_i=X_i(s)+(B-s)Y_i(s)$$

satisface $S_n\equiv B^n\pmod{\mu}$, donde

$$\mu=(s^2-1)-(t-Y)^2=2BY-1>B^n.$$

Las últimas igualdades imponen $S_n=\mu q+T$, $T=Jz_{23}$ y dos márgenes positivos que fuerzan $0<T<\mu$. Por tanto $T=B^n$. La primera norma da $t^2\equiv1\pmod J$; de $J\mid(2t)^n$ se deduce $J\mid2^n$. Luego $J$ es potencia de dos.

Por otra parte, $Y/B^a$ se aproxima por un entero cuya paridad coincide con la de $\binom{a+b}{b}$. En característica dos, la factorización de $(1+x)^{a+b}$ según sus bits muestra que ese binomial es impar exactamente cuando $a$ y $b$ se suman sin acarreo. Los dos márgenes obligan al entero aproximante a ser impar. En la dirección constructiva, la paridad de $b$ controla el signo de la cola y permite elegir los márgenes estrictamente positivos. Esto prueba la disjunción requerida.

La secuencia lógica evita una hipótesis circular de paridad. Antes de aplicar el lema se conocen $P>0$ y $L>J$ por las expresiones empaquetadas, y $J\ge W\ge R>\Theta$ por E01–E04; por tanto se satisfacen todas sus cotas. En la construcción de testigos, $R,W,J$ ya se eligen potencias de dos y hacen par a $P$, de modo que también se cumple la hipótesis adicional de la segunda dirección.

Con $P$ impar, el primer término omitido de la cola es positivo y domina los posteriores; los márgenes fuerzan en cambio un error no positivo. Por tanto el sistema carece de solución en el dominio del lema 5. El ejemplo de S2 ilustra ese signo, sin constituir una instancia del sistema completo.

La secuencia restante es la siguiente. Primero se obtiene $J$ potencia de dos. Como $R\mid W\mid J$, también $R,W$ lo son y $G_w$ es impar. Entonces $L$ es impar y $P$ es par. Restar uno a $L$ borra sólo un bit ausente en $P$, por lo que la disjunción de $L-1$ y $P$ equivale a la de $L$ y $P$.

Las divisiones, sucesiones y potencias utilizadas en esta prueba interpretan o construyen los testigos. No se añaden como primitivas a las cien operaciones del artefacto.

## 7. Prueba del teorema 1

### 7.1. Corrección

Supongamos satisfechas las 28 igualdades por una asignación positiva. Las seis primeras dan $R>\Theta$, $R>d$, $R\mid W\mid J$ y las dos series. El lema 5 hace $J$ potencia de dos. Escribamos $R=2^r$, $W=2^u$, $J=2^v$. La divisibilidad $2^r-1\mid2^u-1$ implica $r\mid u$: al dividir $u=kr+\ell$, $0\le\ell<r$, el resto es $2^\ell-1$ y sólo puede ser cero. Análogamente $r\mid v$. Existen así $w,N$ con $W=R^w$, $J=R^N$ y $1\le w\le N$; las series son $G_w=\sum_{i<w}R^i$ y $G=\sum_{i<N}R^i$.

Los dos bloques inferiores de cada entero empaquetado caben bajo $J$:

$$0<2c\le(R-2)c<I<G_w<W\le J,$$

$$0<X,X_b\le KG\le J-1.$$

Como $J$ es potencia de dos, la disjunción global se separa en

$$G_w\mathbin{\&}(2c)=0,\qquad X\mathbin{\&}X_b=0,\qquad A\mathbin{\&}H_o=0.$$

La razón es posicional: si $J=2^j$, los intervalos de bits $[0,j)$ y $[j,2j)$ contienen los dos bloques inferiores sin solaparse; el bloque que empieza en $2j$ puede tener longitud arbitraria. Las cotas estrictas evitan acarreos entre ellos y la unicidad de la expansión binaria da la equivalencia con las tres disjunciones. No se necesita una cota de longitud para el bloque superior. El lema 4 recupera las fichas; el enlace de §5.3 recupera su palabra inicial $d$. El lema 3 y la inversión del prólogo dan una transición del programa $e$ que emite $p$.

### 7.2. Completitud

Supongamos una emisión. El lema 3 da un mosaico con $N>w$ y dato inicial $d<2^{w-1}$. Elijamos una potencia de dos

$$R>\max(d,\Theta,K_t,4),\qquad W=R^w,\qquad J=R^N,$$

y las series correspondientes. Sean $I$ el entero disperso de sus bits y $X$ el selector de las fichas. Con $c_i=\lfloor d/2^{i+1}\rfloor$ y $c=\sum c_iR^i$, las ecuaciones de transporte y su disjunción se satisfacen.

El bit alto libre da $0<I<G_w$; por tanto $I_b=G_w-I>0$. Como se elige una de $q>1$ posiciones por sitio, $X_b=KG-X>0$. Las condiciones del producto dan $A=\mathcal Y-K_tG$ con soporte disjunto de $H_o$. Además, $X\ge R^{N-1}$ y $WC_S\ge R$, luego $\mathcal Y\ge J>K_tG$ y $A>0$. La cola del selector tras la primera fila tiene cociente $Q>0$, pues $N>w$.

Los márgenes de radio y los cocientes de dimensiones son positivos por elección. Los tres pares disjuntos producen $L,P$ con $P$ par; el sentido constructivo del lema 5 proporciona los testigos restantes. Las cuatro coordenadas libres pueden valer uno. Se obtiene una sola asignación positiva para todo el sistema. Las tablas y constantes no han dependido de la emisión elegida. Esto prueba completitud y uniformidad. $\square$

## 8. Normalización positiva y prueba del teorema 2

Sea $v_i$ el valor del hilo $i$ del circuito original: parámetros en 0–1, testigos en 2–46, constantes en 47–58 y puertas en 59–158. Introducimos una variable positiva para cada salida de puerta. Definimos las magnitudes

$$w_i=\begin{cases}-v_i,&i\in\{146,149\},\\v_i,&\text{en los demás casos}.\end{cases}$$

En los índices de hojas se conserva el valor original.

**Lema 6 — Signos.** En toda solución positiva del sistema original, $v_{146},v_{149}<0$ y todas las otras salidas de puerta son positivas.

**Demostración.** Las igualdades del sistema identifican los márgenes de las restas con testigos positivos. Los casos no inmediatos se concentran en el sistema de Pell. Su primera norma fuerza $s_0\ge2$, mientras $s_4=ms_5\ge2$. La clasificación positiva de la norma de base $s_0$ excluye el índice uno, cuya segunda coordenada es uno, y da $s_4\ge2s_0$. Así $v_{146}=s_0-s_4<0$ y $v_{149}=(s_0-s_4)s_{20}<0$.

El cuadrado 147 es positivo. Para 148 se obtiene

$$(s_0+s_4)^2-1-(s_0-s_4)^2=4s_0s_4-1>0.$$

La igualdad E26 identifica el hilo 150 con $F s_{24}+Js_{23}>0$. La comprobación de los restantes signos usa sumas y productos de positivos o márgenes: $R-1,R-2>0$, $S^2-1\ge3$, $B-2\ge1$, $4s_{26}-3\ge1$ y E25, E27, E28. La tabla completa de puertas permite verificar que se han agotado todos los casos. $\square$

La normalización de una resta ordinaria es $v_b+v_i=v_a$. En el hilo 146 se orienta $w_{17}+w_{146}=w_{21}$. El cuadrado 147 se conserva. Las relaciones de los hilos 149 y 150 son

$$w_{146}w_{37}=w_{149},\qquad w_{149}+w_{150}=w_{36}.$$

Las otras relaciones siguen la sustitución de signos. Cada una tiene exactamente una suma o un producto, y los 28 pares finales no cambian. El recuento es $28+16=44$ sumas y 56 productos.

Dada una solución original, el lema 6 extiende sus 45 coordenadas con las cien magnitudes positivas. Dada una solución AM, se invierte la sustitución de signos; las cien relaciones reconstruyen las puertas originales. La inducción topológica identifica esos valores con la evaluación única del DAG y las 28 comparaciones proporcionan una solución original. Componer con el teorema 1 prueba el teorema 2. $\square$

La orientación de una relación no obliga a resolverla como una instrucción de la máquina original. En AM todos sus operandos y su resultado propuesto son hojas suministradas. El verificador calcula un lado de dos operandos y lo compara con la tercera hoja. Por eso incluso la relación que contiene los hilos 149 y 150 requiere sólo una suma.

En la materialización AM-v1, los identificadores de hojas se permutan por

$$
\rho(i)=\begin{cases}
i,&0\le i<47,\\
i+100,&47\le i<59,\\
i-12,&59\le i<159.
\end{cases}
$$

Para la relación número $j$, con $0\le j<100$, una nueva puerta $159+j$ calcula la operación entre las hojas $\rho(a)$ y $\rho(b)$ y se compara con $\rho(c)$. Se añaden después los 28 pares renumerados. Esta especificación fija un DAG de 159 hojas y cien puertas, sin operandos futuros ni pasos de resolución de ecuaciones.

## 9. Corolario para demostrabilidad efectiva

**Corolario 7.** Para toda presentación efectiva de un cálculo finitario $T$ existe un código positivo $e_T$, calculable a partir de esa presentación e independiente de $P$, tal que

$$T\vdash P\iff\exists w\in\mathbb N_{>0}^{145}\ M_{\mathrm{AM}}(e_T,\ulcorner P\urcorner,w).$$

Los códigos $\ulcorner P\urcorner$ son positivos. Si la presentación original usa códigos $k\in\mathbb N$, se transportan mediante $k\mapsto k+1$ y se recuperan mediante la inversa sobre positivos; no se aplica el teorema 2 con salida cero.

Retenida la presentación, una asignación aceptada permite recuperar efectivamente una derivación de $P$.

**Demostración.** Enumeremos por etapas los axiomas y las instancias de reglas publicadas. En la etapa $s$ se vuelven a considerar las instancias anteriores y las derivaciones finitas disponibles. Cada regla tiene finitas premisas; el máximo de las etapas en que aparecen sus justificaciones garantiza que toda derivación finita termina siendo incorporada. La inducción en las líneas certificadas da corrección y la inducción en el árbol de derivación da completitud.

En cada etapa se conserva una derivación concreta junto a cada conclusión, y se vuelven a considerar todas las instancias publicadas hasta entonces, no sólo las nuevas. Una premisa aparecida tarde no hace perder una regla publicada antes. Se emiten pares derivación/conclusión. Un algoritmo efectivo de simulación por cintas, pilas y macros de registros produce un programa v1; una proyección conserva sólo el canal público de conclusiones. Su código es $e_T$, calculado antes de recibir la proposición. Se transporta $P$ mediante su texto binario, sin consultar su demostrabilidad. Aplicar el teorema 2 da la equivalencia.

Si una asignación es aceptada, la corrección garantiza una emisión pública de $\ulcorner P\urcorner$. Reenumerar las derivaciones de la presentación hasta ese evento termina y devuelve una prueba. Esta recuperación puede ignorar los valores de los testigos después de comprobarlos. Su tiempo y su salida no están acotados por las cien operaciones del verificador. $\square$

La comprobación AM usa cien operaciones aritméticas y 128 comparaciones de igualdad. El dominio contiene 145 testigos positivos y dos parámetros positivos: 147 condiciones de dominio, declaradas aparte y no contadas como puertas. Para el sistema original son 28 comparaciones y 47 condiciones de dominio. Ni generar el enumerador, ni buscar testigos, ni recuperar la derivación pertenecen a esas cien operaciones.

La efectividad pertenece a la hipótesis de presentación: cuantificar en Lean sobre funciones abstractas que publican listas no demuestra que esas funciones sean computables. La prueba matemática del compilador general y sus invariantes se conserva en el dossier; su mecanización completa no forma parte del certificado terminal actual. El suplemento S3 precisa el argumento escrito y sus extremos formalizados.

## 10. Certificación formal y reproducción

La relación `H11.Fuente.Emite` se define por el decodificador y la semántica operacional, sin referencia a MOSAICO. El terminal `H23.Terminal.certificado` combina la equivalencia con emisión, el orden del DAG y su coste. La importación literal del JSON comprueba dimensiones, operadores y referencias; el mismo grafo se utiliza para evaluar y contar.

La etapa histórica original registra Lean 4.35.0. La réplica fría consolidada del núcleo original y de AM utiliza Lean 4.36.0. Los terminales de la distribución científica sellada H100-3 incluyen:

| Declaración | Alcance |
|---|---|
| `H100AM.equivalencia_existencial` | Existencia positiva original↔AM. |
| `H100AM.misma_emision` | Equivalencia de AM con la emisión pública. |
| `H100AM.emision_literal` | Enlace con las relaciones del JSON AM. |
| `H100AM.certificadoAM` | Emisión, 44 sumas, 56 productos y 128 igualdades. |
| `H100AM.indice_exacto` | Índice exacto del segundo punto de Pell. |
| `H100AMV1E.equivalencia` | Sistema AM↔materialización de su verificador. |

Separadamente, el suplemento externo `ComposicionV1Claude.lean`, aportado y compilado por Claude (Anthropic) durante la revisión, demuestra `RevisorClaude.certificado_v1`: emisión equivalente a existencia positiva para AM-v1, constantes del JSON y recuento. Se conserva literalmente su fuente y su espacio de nombres, con crédito explícito. Ese módulo no pertenece al sello científico H100-3 y no se presenta como un terminal original del proyecto. Su disponibilidad y reproducción se describen en §12.

Los terminales semánticos declaran únicamente `propext`, `Classical.choice` y `Quot.sound`. Los contadores y algunas comprobaciones elementales tienen dependencias menores. El control de los bytes usados por el elaborador y el de los tipos comprobados por el kernel son obligaciones complementarias.

La distribución H100-3 documenta 207 módulos del núcleo consolidado: 184 de base y 23 copias reducidas a declaraciones necesarias. Conserva una adaptación explícita de una táctica en `PrefijoHorner`. No se presenta esa consolidación como una recompilación fría de los 300 módulos históricos. Los diez módulos adicionales cuentan con recibos de compilación satisfactorios. La receta distribuida reconstruye los 207 y después los diez desde bibliotecas nuevas.

La reproducción externa documentada en los materiales técnicos se realizó en Linux con Lean 4.36.0: 207 módulos del núcleo y diez adicionales, todos con salida cero. Un control independiente examina 17 terminales. El suplemento externo AM-v1 documenta también salida cero y los tres axiomas estándar para sus dos terminales. La preparación editorial cotejó recibos, hashes de fuentes y los 207 logs; no volvió a ejecutar Lean. No se reclama una recompilación de toda la cadena histórica en Lean 4.35. Véase §12 para acceder a los datos, fuentes y registros técnicos, separados de los informes editoriales.

En esa réplica, dos intentos fallaron por memoria; el tercero terminó con un trabajador y swap. Se observaron unos 15 GB de memoria de trabajo para Circuito y 7.606 s para el núcleo, cifras específicas de ese entorno. 198 de 207 objetos coincidieron byte a byte con los distribuidos en Windows y nueve difirieron, pese a compilar satisfactoriamente las mismas fuentes. La documentación técnica disponible en §12 precisa versiones, memoria y separación de artefactos.

Tres huellas fijan los objetos matemáticos principales:

| Archivo | SHA-256 |
|---|---|
| `combinado-100.json` | `8e4e27ead6b83a68dcc44157f3b09cdaee86f3fed7d9692c9a046ee08ec84845` |
| `MOSAICO-100-AM.json` | `e42a0180c381e8583d445768d2868532f71aee34f1d068bbf1192c20750005e5` |
| `MOSAICO-100-AM-v1.json` | `65bfceac85ba3704e9187156cf7cbe29eb4438b2f579d13bad73451228c2770f` |

El caso $e=501196$ decodifica INC, OUT y HALT: emite uno y se detiene. El dossier conserva la prueba positiva para $(501196,1)$ y la exclusión del par $(501196,4194305)$ en el circuito final, deducida de `ContraEjemplo23.espurio` y la equivalencia `H23.Terminal.emision`. Este segundo par fue un contraejemplo a un recorte anterior que conservaba una suma de complementos pero había perdido una restricción de soporte. Su conservación como regresión permite distinguir artefactos del mismo coste con semánticas diferentes.

## 11. Relación con Jones y límites de la contribución

En [1, p. 338], la resta se cuenta como una forma de suma y se distingue el coste del sistema del de una ecuación única. En [2, p. 862], la medida comprende sumas, restas y productos para comprobar una solución propuesta. En [3, p. 553], la resta vuelve a describirse como suma con signo. Por ello, eliminar las restas no repara una prohibición histórica: proporciona una presentación positiva más restrictiva que la evaluación entera original.

La comparación exige distinguir las convenciones. El teorema 1 cuenta puertas de un DAG con reutilización entre igualdades; sus expresiones expandidas no tienen coste cien. El teorema 2 proporciona cien operaciones independientes y elimina esta dependencia del almacenamiento de resultados calculados. Ambas versiones suministran gratuitamente constantes enteras fijas de tamaño arbitrario, que codifican la tabla del intérprete. No se establece una cota de cien si se exige construir esas constantes desde coeficientes pequeños. No se ha identificado un contrato histórico idéntico en todos estos detalles; la presentación AM no reconstruye el circuito histórico ni audita retrospectivamente el recuento de Jones.

La formalización de relaciones diofánticas tiene antecedentes que deben distinguirse de una cota operacional concreta. Carneiro [4] formaliza en Lean la representabilidad diofántica de la exponenciación, con resultados sobre Pell. Larchey-Wendling y Forster [5] mecanizan DPRM en Coq mediante una cadena que pasa por máquinas de Minsky y FRACTRAN. Bayer y David [6] formalizan en Isabelle/HOL una construcción cuantitativa de pares universales relativos al número de incógnitas y al grado, con un teorema de transferencia que parte de un par universal sobre los naturales. Estos objetos de certificación son diferentes del presupuesto de puertas de un verificador fijo. No se deriva de esta comparación una reivindicación de primera formalización de DPRM, de Pell o de representaciones universales, ni se cierra la prioridad de una certificación específica de cien operaciones.

Las construcciones comparten codificación posicional, máscaras, relaciones de Pell y lectura de coeficientes. La realización aquí especificada usa un mosaico de ejecución, un producto de tres bandas y un sistema que comparte la escala con la lectura de una paridad binomial. Estas diferencias describen el objeto concreto; no prueban prioridad histórica de cada técnica o de su composición. La fase de construcción se mantuvo documentalmente separada de la consulta posterior a Jones. Ese registro de proceso no prueba ausencia de conocimiento previo ni novedad bibliográfica.

Definamos $m_{\mathrm{DAG}}$ como el mínimo número de puertas aritméticas entre los verificadores de §2.2 que representan exactamente la relación $\operatorname{Emite}$ de la numeración de §2.1, para todos los parámetros positivos. Se permiten sumas, restas y productos, reutilización y cualquier número finito de testigos positivos y comparaciones. Las constantes enteras fijas de cualquier tamaño son hojas gratuitas; comparaciones y dominio no se cobran.

Definamos $m_{\mathrm{AM}}$ del mismo modo, restringiendo la presentación a relaciones independientes $a+b=c$ o $ab=c$ sobre hojas suministradas, más comparaciones de hojas, con testigos positivos y sin reutilizar resultados calculados entre ecuaciones. Se cuenta una operación por relación aritmética; el número de testigos no se fija en la minimización. Los dos conjuntos son no vacíos por los teoremas 1 y 2, y sus costes son naturales. Por tanto sus mínimos existen y

$$m_{\mathrm{DAG}}\le100,\qquad m_{\mathrm{AM}}\le100.$$

No se determina el mínimo exacto en ninguna de las dos clases. La principal contribución presentada es la realización explícita y verificable del presupuesto, con parámetros y semántica fijados, datos literales, demostración en ambas direcciones y normalización positiva certificada. La prioridad específica de esa realización y de su certificación requiere una evaluación bibliográfica adicional.

## 12. Disponibilidad de datos y código

El objeto científico base es H100-3-REPRODUCIBLE.zip, SHA-256 `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba`. Contiene las dependencias completas, los JSON, los scripts originales y la receta de compilación. El paquete editorial v0.4 conserva copias de lectura y no lo sustituye. Los datos exactos y sus huellas se enumeran en [DISPONIBILIDAD-DATOS-Y-CODIGO.md](DISPONIBILIDAD-DATOS-Y-CODIGO.md).

El suplemento externo AM-v1 se distribuye con su fuente literal, procedencia, recibo de compilación y procedimiento de reproducción. Se distingue del sello H100-3. Los informes de revisión y respuestas editoriales son documentación de gestión; no se usan como sustitutos de las fuentes y registros técnicos del suplemento.

## Referencias

[1] James P. Jones. *Three Universal Representations of Recursively Enumerable Sets*. The Journal of Symbolic Logic 43(2), 335–351, 1978. [DOI: 10.2307/2272832](https://doi.org/10.2307/2272832).

[2] James P. Jones. *Undecidable Diophantine Equations*. Bulletin of the American Mathematical Society, nueva serie, 3(2), 859–862, 1980. [DOI: 10.1090/S0273-0979-1980-14832-6](https://doi.org/10.1090/S0273-0979-1980-14832-6).

[3] James P. Jones. *Universal Diophantine Equation*. The Journal of Symbolic Logic 47(3), 549–571, 1982. [DOI: 10.2307/2273588](https://doi.org/10.2307/2273588).

[4] Mario Carneiro. *A Lean Formalization of Matiyasevič’s Theorem*. 2018. [arXiv:1802.01795v1](https://arxiv.org/abs/1802.01795v1). La referencia se utiliza para el alcance declarado de exponenciación y Pell; no para una cota de cien puertas.

[5] Dominique Larchey-Wendling y Yannick Forster. *Hilbert’s Tenth Problem in Coq*. FSCD 2019, LIPIcs 131, 27:1–27:20. [DOI: 10.4230/LIPIcs.FSCD.2019.27](https://doi.org/10.4230/LIPIcs.FSCD.2019.27).

[6] Jonas Bayer y Marco David. *A Formal Proof of Complexity Bounds on Diophantine Equations*. ITP 2025, LIPIcs 352, 3:1–3:18. [DOI: 10.4230/LIPIcs.ITP.2025.3](https://doi.org/10.4230/LIPIcs.ITP.2025.3).

## Suplementos matemáticos de esta versión

- [S1. Simulación de la máquina, fichas, fronteras y transporte](apendices/S1-SIMULACION-Y-MOSAICOS.md).
- [S2. Descenso, ancla y extracción en las relaciones de Pell](apendices/S2-PELL-Y-COEFICIENTES.md).
- [S3. Puente efectivo con la demostrabilidad y alcance formal](apendices/S3-PUENTE-EFECTIVO.md).
- [S4. ROM de 226 instrucciones](apendices/S4-ROM.md).
- [S5. Simulación efectiva de cinta por registros](apendices/S5-COMPILADOR-DE-CINTA.md).
- [S6. Hipótesis y correspondencia entre texto y Lean](apendices/S6-MAPA-DE-DEMOSTRACION.md).

Los suplementos S1, S3, S4 y S5 conservan sus argumentos de origen y añaden, donde se indica, precisiones editoriales de hipótesis. S2 desarrolla la demostración aritmética comprimida de v0.1. S6 organiza la correspondencia formal. La procedencia y las incidencias de esta revisión están registradas fuera del cuerpo científico; los JSON y los fuentes Lean no se han modificado. El paquete de manuscrito no sustituye la distribución integral H100-3 necesaria para compilar.


## Apéndice A. Las 28 igualdades y los 45 testigos

Sean $e,p$ los hilos 0 y 1. Ambos recorren los naturales estrictamente positivos. Las 45 coordenadas $v_1,\dots,v_{45}$ recorren ese mismo dominio. Los hilos intermedios se evalúan en $\mathbb Z$. Por definición, $\operatorname{MOSAICO}_{100}(e,p,\mathbf v)$ es la conjunción de E01 a E28 para **una sola** asignación de esas coordenadas. Un par de índices $(a,b)$ ordena comparar los valores de los hilos $a,b$, numerados desde cero como en el JSON.

### Abreviaturas de polinomios

Las abreviaturas de esta tabla se sustituyen de arriba abajo; sus únicos argumentos son las hojas. $\Theta,K,C_0,C_E,C_S,h,K_o,K_t$ denotan constantes del circuito. $h=D-1$ y $D=2^{22}$. Se usa yuxtaposición para el producto y el exponente 2 para el cuadrado. El anexo de operaciones identifica las puertas que calculan cada expresión.

| Abreviatura | Expresión |
|---|---|
| $d$ | $(e+p)^{2}+e$ |
| $H$ | $K_o\,(G+J)$ |
| $n$ | $G_w+J\,(X+J\,A)$ |
| $P$ | $2\,c+J\,(X_b+J\,H)$ |
| $m$ | $n+2\,P$ |
| $S$ | $s_{0}+s_{4}$ |
| $V$ | $S^{2}-1$ |
| $B$ | $(S-1)\,V\,s_{10}^{2}$ |
| $U$ | $s_{0}-s_{4}$ |
| $F$ | $V-U^{2}$ |
| $T$ | $J\,s_{23}$ |
| $Z$ | $F-(4\,s_{26}-3)\,T$ |

### Comparaciones físicas

| Fila | Hilos del JSON | Igualdad |
|---|---|---|
| E01 | 60, 5 | $R-\Theta=g_r$ |
| E02 | 64, 6 | $R-d=g_d$ |
| E03 | 65, 3 | $R\,t=W$ |
| E04 | 66, 4 | $W\,u=J$ |
| E05 | 68, 69 | $G_w\,(R-1)=W-1$ |
| E06 | 70, 71 | $G\,(R-1)=J-1$ |
| E07 | 74, 11 | $d+(R-2)\,c=I$ |
| E08 | 75, 9 | $I+I_b=G_w$ |
| E09 | 76, 77 | $X+X_b=K\,G$ |
| E10 | 86, 82 | $K_t\,G+A=X\,(C_0+R\,C_E+W\,C_S)$ |
| E11 | 14, 98 | $X=W\,Q+G_w+h\,I$ |
| E12 | 108, 105 | $s_{0}^{2}-1=m\,(m+2)\,s_{1}^{2}$ |
| E13 | 18, 107 | $s_{1}=m\,J\,s_{2}$ |
| E14 | 109, 112 | $s_{3}^{2}=1+(s_{0}^{2}-1)\,s_{4}^{2}$ |
| E15 | 21, 113 | $s_{4}=m\,s_{5}$ |
| E16 | 117, 120 | $s_{6}^{2}=1+V\,s_{7}^{2}$ |
| E17 | 24, 121 | $s_{7}=s_{4}\,s_{8}$ |
| E18 | 122, 125 | $s_{9}^{2}=1+V\,s_{10}^{2}$ |
| E19 | 130, 133 | $s_{12}^{2}=1+B\,(B-2)\,s_{13}^{2}$ |
| E20 | 27, 134 | $s_{10}=s_{7}^{2}\,s_{14}$ |
| E21 | 30, 136 | $s_{13}=s_{9}\,s_{17}+s_{7}$ |
| E22 | 30, 138 | $s_{13}=m+s_{7}\,s_{18}$ |
| E23 | 139, 142 | $s_{19}^{2}=1+V\,s_{20}^{2}$ |
| E24 | 37, 144 | $s_{20}=n+m\,s_{21}$ |
| E25 | 145, 39 | $s_{6}-s_{20}=s_{22}$ |
| E26 | 150, 153 | $U\,s_{20}+s_{19}=F\,s_{24}+T$ |
| E27 | 157, 44 | $Z=s_{27}$ |
| E28 | 158, 45 | $T-Z=s_{28}$ |

E01–E06 obligan al radio a superar tanto el umbral como el dato y fijan los cocientes y las series. E07–E09 fijan el transporte y los dos complementos. E10 es la medición de colores y unicidad de ficha. E11 enlaza el residuo del selector con la entrada. E12–E28 son el puerto aritmético: sus entradas son $n,m,J$ y sus testigos son $s_0,\ldots,s_{28}$. E12 es una norma de Pell porque $(m+1)^2-1=m(m+2)$; E19 también lo es porque $(B-1)^2-1=B(B-2)$. Como $s_{27},s_{28}>0$, E27–E28 dan $0<Z<T$. La puerta de E28 reutiliza el hilo que calcula $Z$.

### Las 45 coordenadas

La primera columna numera las coordenadas existenciales desde uno. Los subíndices de $s$ numeran desde cero las coordenadas internas del puerto, denominadas `z0` a `z28` en el fuente Lean. Las expresiones de cociente describen la función del testigo en una solución y se deducen de las igualdades por multiplicación.

| Coordenada | Hilo | Símbolo | Función |
|---:|---:|---|---|
| 1 | 2 | $R$ | Radio de empaquetado de cada celda; en una solución es potencia de dos. |
| 2 | 3 | $W$ | Peso de una fila completa de anchura $w$, igual a $R^w$. |
| 3 | 4 | $J$ | Peso de las $N$ celdas, igual a $R^N$. |
| 4 | 5 | $g_r$ | Margen estricto que impone $R>\Theta$. |
| 5 | 6 | $g_d$ | Margen estricto que impone $R>d$. |
| 6 | 7 | $t$ | Cociente positivo $W/R$. |
| 7 | 8 | $u$ | Cociente positivo $J/W$. |
| 8 | 9 | $G_w$ | Serie de unos $1+R+\cdots+R^{w-1}$ de la primera fila. |
| 9 | 10 | $G$ | Serie de unos $1+R+\cdots+R^{N-1}$ de todos los sitios. |
| 10 | 11 | $I$ | Bits de la entrada en los sitios de la primera fila, con pesos $R^i$. |
| 11 | 12 | $c$ | Mitad del transporte del dato. La representación en sitios da $I=d+(R-2)c$. |
| 12 | 13 | $I_b$ | Complemento positivo de $I$ hasta $G_w$. |
| 13 | 14 | $X$ | Selección global. La celda de índice de ficha $j$ porta el dígito $D^j$. |
| 14 | 15 | $X_b$ | Complemento de la selección hasta el conjunto de posiciones permitidas $KG$. |
| 15 | 16 | $A$ | Exceso del producto de observación sobre $K_tG$, sometido a la máscara $H$. |
| 16 | 17 | $s_{0}$ | Primera coordenada del primer par de Pell, de base $m+1$. |
| 17 | 18 | $s_{1}$ | Segunda coordenada de ese par; E13 impone su divisibilidad por $mJ$. |
| 18 | 19 | $s_{2}$ | Cociente positivo de $s_1$ por $mJ$. |
| 19 | 20 | $s_{3}$ | Primera coordenada del par de Pell de base $s_0$. |
| 20 | 21 | $s_{4}$ | Segunda coordenada de ese par y término del módulo $F$. |
| 21 | 22 | $s_{5}$ | Cociente positivo $s_4/m$. |
| 22 | 23 | $s_{6}$ | Primera coordenada del primer par auxiliar de base $S$. |
| 23 | 24 | $s_{7}$ | Segunda coordenada de ese par y módulo de la congruencia E22. |
| 24 | 25 | $s_{8}$ | Cociente positivo $s_7/s_4$. |
| 25 | 26 | $s_{9}$ | Primera coordenada del segundo par auxiliar de base $S$; módulo de E21. |
| 26 | 27 | $s_{10}$ | Segunda coordenada de ese par; un múltiplo positivo de $s_7^2$. |
| 27 | 28 | $s_{11}$ | Coordenada libre, heredada de la parametrización del puerto; se puede tomar 1. |
| 28 | 29 | $s_{12}$ | Primera coordenada del par de Pell de base $B-1$. |
| 29 | 30 | $s_{13}$ | Segunda coordenada de ese par, enlazada por E21 y E22. |
| 30 | 31 | $s_{14}$ | Cociente positivo $s_{10}/s_7^2$. |
| 31 | 32 | $s_{15}$ | Coordenada libre; se puede tomar 1. |
| 32 | 33 | $s_{16}$ | Coordenada libre; se puede tomar 1. |
| 33 | 34 | $s_{17}$ | Cociente positivo $(s_{13}-s_7)/s_9$. |
| 34 | 35 | $s_{18}$ | Cociente positivo $(s_{13}-m)/s_7$. |
| 35 | 36 | $s_{19}$ | Primera coordenada del último par de Pell de base $S$. |
| 36 | 37 | $s_{20}$ | Segunda coordenada del último par; E24 fija el residuo $n$ módulo $m$. |
| 37 | 38 | $s_{21}$ | Cociente positivo $(s_{20}-n)/m$. |
| 38 | 39 | $s_{22}$ | Margen positivo $s_6-s_{20}$. |
| 39 | 40 | $s_{23}$ | Factor positivo que hace del valor $T$ un múltiplo de $J$. |
| 40 | 41 | $s_{24}$ | Cociente positivo de la descomposición $Us_{20}+s_{19}=Fs_{24}+T$. |
| 41 | 42 | $s_{25}$ | Coordenada libre; se puede tomar 1. |
| 42 | 43 | $s_{26}$ | Índice entero positivo del redondeo. Su valor fija el factor $4s_{26}-3$. |
| 43 | 44 | $s_{27}$ | Holgura inferior de la ventana de redondeo; su valor es $Z$. |
| 44 | 45 | $s_{28}$ | Holgura superior de la ventana de redondeo; su valor es $T-Z$. |
| 45 | 46 | $Q$ | Cociente positivo tras retirar la fila semilla del selector $X$ módulo $W$. |

**Lema B24.1 (fidelidad).** Para toda asignación de las hojas, cada lado de las 28 igualdades representa el mismo polinomio que su extremo en el JSON. En efecto, en el anillo de polinomios sobre los parámetros, testigos y las ocho constantes simbólicas, a una hoja se le asocia su indeterminada o entero. Si se conoce el polinomio de los dos operandos de una puerta, se suman o restan sus coeficientes, o se convolucionan sus monomios para el producto. La inducción en el índice del hilo demuestra que evaluar el polinomio e interpretar el DAG conmutan. Aplicando el mismo desarrollo a las abreviaturas y a las 28 filas, coinciden los dos diccionarios de coeficientes de cada par de extremos homólogos. El algoritmo reproducible de la auditoría B efectúa las 56 comparaciones exactas. La igualdad de polinomios sobre indeterminadas permite después especializar simultáneamente todas las constantes a sus valores certificados.


## Apéndice B. Definición exacta de las constantes

La [tabla final de 1.289 fichas](artefactos/fichas-102.json) acompaña esta entrega. Junto con las fórmulas de §5.1, determina directamente todas las constantes. El algoritmo histórico descrito abajo reconstruye esa tabla a partir de las 1.287 fichas anteriores; esa entrada histórica pertenece a la distribución científica completa.

Sea $t_j=(o_j,e'_j,n_j,s_j)$ la cuádrupla oeste, este, norte y sur en la posición $j$ de la tabla, con $0\le j<q$. La notación $e'_j$ distingue la cara este del parámetro $e$. El orden forma parte de la especificación de la tabla. Se fija $q=1289$, $M=461$, $D=2^{22}$ y

$$\Phi(f)=\sum_{j=0}^{q-1}f_jD^{q-1-j},\qquad a=D^{q-1},\qquad b=D^{3q-1},\qquad c=D^{5q-1}.$$

Aquí $a,b,c$ son constantes locales de esta fórmula; el testigo de transporte $c$ se define en el anexo de ecuaciones. Por ejemplo, $\Phi(M-o)$ denota $\Phi(j\mapsto M-o_j)$. El entero $K$ es una serie de $q$ unos en base $D$. Un dígito selector $D^j$ desplaza los coeficientes de la ficha $j$ a las posiciones $q-1,3q-1,5q-1$. De ahí vienen las potencias utilizadas en los tres campos. Para $K_o$ los dígitos $D-1$ cubren completos los campos observados y para $K_t$ los tres dígitos son $1,M,M$.

| Hilo | Nombre | Definición exacta | Bits | Dígitos decimales | SHA-256 |
|---:|---|---|---:|---:|---|
| 47 | $1$ | $1$ | 1 | 1 | `6b86b273ff34fce19d6b804eff5a3f5747ada4eaa22f1d49c01e52ddb7875b4b` |
| 48 | $2$ | $2$ | 2 | 1 | `d4735e3a265e16eee03f59718b9b5d03019c07d8b6c51f90da3a666eec13ab35` |
| 49 | $\Theta$ | $D^{6q}$ | 170149 | 51220 | `9a133810ca9b7ad5f4be8ac19d00367e6b85fa0d884626fdfd645e46482251e4` |
| 50 | $K$ | $\sum_{j=0}^{q-1}D^j$ | 28337 | 8530 | `301771848cd0e00532caf26e062a64f38527805f2bf1e121147cae65bcd9c5f0` |
| 51 | $C_0$ | $K+D^{2q}\Phi(M-o)+D^{4q}\Phi(M-n)$ | 141777 | 42680 | `77b042b9097c40903ffb2014f67296f6337a100d5686da488727645da2936b45` |
| 52 | $C_E$ | $D^{2q}\Phi(e')$ | 85015 | 25593 | `b2df26c1deb72f584d6fee74ca8b955d806d3dcc9c30bbe94d8d05b650d94c43` |
| 53 | $C_S$ | $D^{4q}\Phi(s)$ | 141777 | 42680 | `27858084dd5c81e95cf1379326058261163e796fc901a5edb0033c6e633feaed` |
| 54 | $h$ | $D-1$ | 22 | 7 | `5f06f5e95c8c81f42f04cfad5e9e5fe78cf8e6409e1613cc0ff8915864eaf492` |
| 55 | $K_o$ | $(D-1)(a+b+c)$ | 141790 | 42684 | `fba7a6a4c09771f055d4b6ac34e935d1a35238e97dca98476cd5fd0e90649b15` |
| 56 | $K_t$ | $a+M(b+c)$ | 141777 | 42680 | `0fe28d66f1472873efcffff98936c2fe1bfa3d97a697c7de1cccaf904c8234c2` |
| 57 | $4$ | $4$ | 3 | 1 | `4b227777d4dd1fc61c6f884f48641d02b4d121d3fd328cb08b5531fcacdabf8a` |
| 58 | $3$ | $3$ | 2 | 1 | `4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce` |

La huella individual se toma sobre los bytes ASCII de la escritura decimal canónica del entero, sin prefijo, espacios ni terminador de línea. La huella de un fichero JSON se toma sobre sus bytes completos.

### Algoritmo de reconstrucción

1. Leer el apéndice literal de 1287 cuádruplas de MOSAICO-104, `H100-2.2/continuacion-119/prefijo/pistas/fichas.json`. Iniciar la lista nueva con $(0,0,0,460)$ y $(0,0,0,461)$. Recorrer la lista antigua en orden; para cada $(o,e',n,s)$ añadir $(o,e',n+460,s)$ si $n=0$ o $n=1$, y añadir la cuádrupla antigua en cualquier otro caso. La lista obtenida coincide entrada por entrada con `H100-2.3/via-a/fichas-102.json`.
2. Para cada uno de los cuatro vectores de valores $M-o_j,e'_j,M-n_j,s_j$, inicializar un acumulador entero en cero. Para $j=0,\ldots,1288$, multiplicar el acumulador por $D$ y añadir la componente $j$. Tras $k$ pasos contiene $\sum_{j<k}f_jD^{k-1-j}$ por inducción sobre $k$. El último valor es $\Phi(f)$.
3. Calcular $a,b,c$, la serie de unos $K=(D^q-1)/(D-1)$ y las doce expresiones en el orden de la tabla. Comparar sus enteros, uno por uno, con el arreglo `constantes`. El programa independiente usa aritmética entera de precisión arbitraria. La descripción de 104 y su tabla explicitan las fichas del intérprete de las que se parte.

**Lema B24.3 (uniformidad de las hojas).** La lista de partida está dada íntegramente por el apéndice literal. Las dos fichas nuevas, la transformación de colores, los límites de los bucles y la base $D$ son fijos. La inducción de Horner demuestra que el algoritmo produce las expresiones escritas. Compararlas con los doce enteros literales certifica sus valores para cualquier asignación de las hojas variables. La reproducción no recibe parámetros de una ejecución. En el circuito cada uno de estos enteros es una hoja.

SHA-256 de la tabla de 104: `e9097aac3c3b836261921118b437bcf9c32f1c83913be1e21b75b46ffc515a4a`. SHA-256 de la tabla final: `f7dd879d7a3d5f589ddd39e5090afffd3747c7aeeb45dc60d065fd10ffb5809c`.

Desde la raíz de la extracción científica completa H100-3, `python -X utf8 -B H100-2.4/auditores/B/auditar.py` reconstruye la tabla y las constantes, comprueba los 56 lados del sistema y ejecuta los controles de alteraciones.


## Apéndice C. Las cien operaciones del circuito original

Los identificadores P001–P100 siguen el orden literal del arreglo `puertas`. La puerta P001 produce el hilo 59 y P100 el hilo 158. La columna de operandos conserva tanto las referencias repetidas como el orden de la resta. Las dependencias enumeran las puertas inmediatamente anteriores que suministran operandos. La última columna incluye toda comparación alcanzable a través de cualquier camino del DAG.

| Hoja | Contenido |
|---|---|
| 0 | $e$ |
| 1 | $p$ |
| 2 | $R$ |
| 3 | $W$ |
| 4 | $J$ |
| 5 | $g_r$ |
| 6 | $g_d$ |
| 7 | $t$ |
| 8 | $u$ |
| 9 | $G_w$ |
| 10 | $G$ |
| 11 | $I$ |
| 12 | $c$ |
| 13 | $I_b$ |
| 14 | $X$ |
| 15 | $X_b$ |
| 16 | $A$ |
| 17 | $s_{0}$ |
| 18 | $s_{1}$ |
| 19 | $s_{2}$ |
| 20 | $s_{3}$ |
| 21 | $s_{4}$ |
| 22 | $s_{5}$ |
| 23 | $s_{6}$ |
| 24 | $s_{7}$ |
| 25 | $s_{8}$ |
| 26 | $s_{9}$ |
| 27 | $s_{10}$ |
| 28 | $s_{11}$ |
| 29 | $s_{12}$ |
| 30 | $s_{13}$ |
| 31 | $s_{14}$ |
| 32 | $s_{15}$ |
| 33 | $s_{16}$ |
| 34 | $s_{17}$ |
| 35 | $s_{18}$ |
| 36 | $s_{19}$ |
| 37 | $s_{20}$ |
| 38 | $s_{21}$ |
| 39 | $s_{22}$ |
| 40 | $s_{23}$ |
| 41 | $s_{24}$ |
| 42 | $s_{25}$ |
| 43 | $s_{26}$ |
| 44 | $s_{27}$ |
| 45 | $s_{28}$ |
| 46 | $Q$ |
| 47 | $1$ |
| 48 | $2$ |
| 49 | $\Theta$ |
| 50 | $K$ |
| 51 | $C_0$ |
| 52 | $C_E$ |
| 53 | $C_S$ |
| 54 | $h$ |
| 55 | $K_o$ |
| 56 | $K_t$ |
| 57 | $4$ |
| 58 | $3$ |

### Listado en orden de evaluación

| Puerta | Operación | Operando 1 | Operando 2 | Hilo resultado | Puertas de las que depende directamente | Igualdades que lo usan |
|---|---|---:|---:|---:|---|---|
| P001 | × | 48 | 12 | 59 | Sólo hojas | E12, E13, E15, E22, E24 |
| P002 | − | 2 | 49 | 60 | Sólo hojas | E01 |
| P003 | + | 0 | 1 | 61 | Sólo hojas | E02, E07 |
| P004 | × | 61 | 61 | 62 | P003 | E02, E07 |
| P005 | + | 62 | 0 | 63 | P004 | E02, E07 |
| P006 | − | 2 | 63 | 64 | P005 | E02 |
| P007 | × | 2 | 7 | 65 | Sólo hojas | E03 |
| P008 | × | 3 | 8 | 66 | Sólo hojas | E04 |
| P009 | − | 2 | 47 | 67 | Sólo hojas | E05, E06 |
| P010 | × | 9 | 67 | 68 | P009 | E05 |
| P011 | − | 3 | 47 | 69 | Sólo hojas | E05 |
| P012 | × | 10 | 67 | 70 | P009 | E06 |
| P013 | − | 4 | 47 | 71 | Sólo hojas | E06 |
| P014 | − | 2 | 48 | 72 | Sólo hojas | E07 |
| P015 | × | 72 | 12 | 73 | P014 | E07 |
| P016 | + | 63 | 73 | 74 | P005, P015 | E07 |
| P017 | + | 11 | 13 | 75 | Sólo hojas | E08 |
| P018 | + | 14 | 15 | 76 | Sólo hojas | E09 |
| P019 | × | 50 | 10 | 77 | Sólo hojas | E09 |
| P020 | × | 3 | 53 | 78 | Sólo hojas | E10 |
| P021 | × | 2 | 52 | 79 | Sólo hojas | E10 |
| P022 | + | 51 | 79 | 80 | P021 | E10 |
| P023 | + | 80 | 78 | 81 | P020, P022 | E10 |
| P024 | × | 14 | 81 | 82 | P023 | E10 |
| P025 | + | 10 | 4 | 83 | Sólo hojas | E12, E13, E15, E22, E24 |
| P026 | × | 55 | 83 | 84 | P025 | E12, E13, E15, E22, E24 |
| P027 | × | 56 | 10 | 85 | Sólo hojas | E10 |
| P028 | + | 85 | 16 | 86 | P027 | E10 |
| P029 | × | 4 | 16 | 87 | Sólo hojas | E12, E13, E15, E22, E24 |
| P030 | + | 87 | 14 | 88 | P029 | E12, E13, E15, E22, E24 |
| P031 | × | 4 | 88 | 89 | P030 | E12, E13, E15, E22, E24 |
| P032 | + | 89 | 9 | 90 | P031 | E12, E13, E15, E22, E24 |
| P033 | × | 4 | 84 | 91 | P026 | E12, E13, E15, E22, E24 |
| P034 | + | 91 | 15 | 92 | P033 | E12, E13, E15, E22, E24 |
| P035 | × | 4 | 92 | 93 | P034 | E12, E13, E15, E22, E24 |
| P036 | + | 93 | 59 | 94 | P001, P035 | E12, E13, E15, E22, E24 |
| P037 | × | 54 | 11 | 95 | Sólo hojas | E11 |
| P038 | + | 9 | 95 | 96 | P037 | E11 |
| P039 | × | 3 | 46 | 97 | Sólo hojas | E11 |
| P040 | + | 97 | 96 | 98 | P038, P039 | E11 |
| P041 | × | 48 | 94 | 99 | P036 | E12, E13, E15, E22, E24 |
| P042 | + | 90 | 99 | 100 | P032, P041 | E12, E13, E15, E22, E24 |
| P043 | + | 48 | 100 | 101 | P042 | E12 |
| P044 | × | 100 | 101 | 102 | P042, P043 | E12 |
| P045 | × | 17 | 17 | 103 | Sólo hojas | E12, E14 |
| P046 | × | 18 | 18 | 104 | Sólo hojas | E12 |
| P047 | × | 102 | 104 | 105 | P044, P046 | E12 |
| P048 | × | 4 | 19 | 106 | Sólo hojas | E13 |
| P049 | × | 100 | 106 | 107 | P042, P048 | E13 |
| P050 | − | 103 | 47 | 108 | P045 | E12, E14 |
| P051 | × | 20 | 20 | 109 | Sólo hojas | E14 |
| P052 | × | 21 | 21 | 110 | Sólo hojas | E14 |
| P053 | × | 108 | 110 | 111 | P050, P052 | E14 |
| P054 | + | 47 | 111 | 112 | P053 | E14 |
| P055 | × | 100 | 22 | 113 | P042 | E15 |
| P056 | + | 17 | 21 | 114 | Sólo hojas | E16, E18, E19, E23, E26, E27, E28 |
| P057 | × | 114 | 114 | 115 | P056 | E16, E18, E19, E23, E26, E27, E28 |
| P058 | − | 115 | 47 | 116 | P057 | E16, E18, E19, E23, E26, E27, E28 |
| P059 | × | 23 | 23 | 117 | Sólo hojas | E16 |
| P060 | × | 24 | 24 | 118 | Sólo hojas | E16, E20 |
| P061 | × | 116 | 118 | 119 | P058, P060 | E16 |
| P062 | + | 47 | 119 | 120 | P061 | E16 |
| P063 | × | 21 | 25 | 121 | Sólo hojas | E17 |
| P064 | × | 26 | 26 | 122 | Sólo hojas | E18 |
| P065 | × | 27 | 27 | 123 | Sólo hojas | E18, E19 |
| P066 | × | 116 | 123 | 124 | P058, P065 | E18, E19 |
| P067 | + | 47 | 124 | 125 | P066 | E18 |
| P068 | − | 114 | 47 | 126 | P056 | E19 |
| P069 | × | 126 | 124 | 127 | P066, P068 | E19 |
| P070 | − | 127 | 48 | 128 | P069 | E19 |
| P071 | × | 127 | 128 | 129 | P069, P070 | E19 |
| P072 | × | 29 | 29 | 130 | Sólo hojas | E19 |
| P073 | × | 30 | 30 | 131 | Sólo hojas | E19 |
| P074 | × | 129 | 131 | 132 | P071, P073 | E19 |
| P075 | + | 47 | 132 | 133 | P074 | E19 |
| P076 | × | 118 | 31 | 134 | P060 | E20 |
| P077 | × | 26 | 34 | 135 | Sólo hojas | E21 |
| P078 | + | 135 | 24 | 136 | P077 | E21 |
| P079 | × | 24 | 35 | 137 | Sólo hojas | E22 |
| P080 | + | 100 | 137 | 138 | P042, P079 | E22 |
| P081 | × | 36 | 36 | 139 | Sólo hojas | E23 |
| P082 | × | 37 | 37 | 140 | Sólo hojas | E23 |
| P083 | × | 116 | 140 | 141 | P058, P082 | E23 |
| P084 | + | 47 | 141 | 142 | P083 | E23 |
| P085 | × | 100 | 38 | 143 | P042 | E24 |
| P086 | + | 90 | 143 | 144 | P032, P085 | E24 |
| P087 | − | 23 | 37 | 145 | Sólo hojas | E25 |
| P088 | − | 17 | 21 | 146 | Sólo hojas | E26, E27, E28 |
| P089 | × | 146 | 146 | 147 | P088 | E26, E27, E28 |
| P090 | − | 116 | 147 | 148 | P058, P089 | E26, E27, E28 |
| P091 | × | 146 | 37 | 149 | P088 | E26 |
| P092 | + | 149 | 36 | 150 | P091 | E26 |
| P093 | × | 148 | 41 | 151 | P090 | E26 |
| P094 | × | 4 | 40 | 152 | Sólo hojas | E26, E27, E28 |
| P095 | + | 151 | 152 | 153 | P093, P094 | E26 |
| P096 | × | 57 | 43 | 154 | Sólo hojas | E27, E28 |
| P097 | − | 154 | 58 | 155 | P096 | E27, E28 |
| P098 | × | 155 | 152 | 156 | P094, P097 | E27, E28 |
| P099 | − | 148 | 156 | 157 | P090, P098 | E27, E28 |
| P100 | − | 152 | 157 | 158 | P094, P099 | E28 |

### Verificación del recuento

SHA-256 del JSON original: `8e4e27ead6b83a68dcc44157f3b09cdaee86f3fed7d9692c9a046ee08ec84845`.
**Lema B24.2 (estructura y coste).** Hay dos parámetros, 45 hojas testigo y 12 hojas constantes. Para cada fila que produce $i=59,\ldots,158$, el verificador comprueba que el signo pertenece a $\{+,-,\times\}$ y que $0\le a,b<i$. La desigualdad estricta prueba la aciclicidad. Comprueba también que todos los índices de las 28 comparaciones están entre 0 y 158. Para obtener la última columna se marca cada extremo con el número de su igualdad y se recorren los hilos de mayor a menor pasando sus marcas a sus dos operandos. En ese orden todos los sucesores de un hilo ya le han transmitido sus marcas. Por inducción, al terminar, el conjunto de cada hilo consta exactamente de las comparaciones que lo usan. Los 100 conjuntos de las puertas son no vacíos.

El conteo directo distingue 28 sumas, 16 restas y 56 multiplicaciones. El total es 100.

El precio por cada puerta binaria es uno, también para los cuadrados y los productos por constantes. Una hoja leída varias veces conserva su valor y el resultado de una puerta se puede distribuir a varios sucesores. Los parámetros y testigos se suministran como hojas, las constantes son enteros fijos y las comparaciones se aplican a hilos ya calculados. El dominio de los testigos forma parte de la cuantificación. En consecuencia, ni el tamaño en bits de las hojas ni las operaciones de lectura, selección de un testigo o comprobación de positividad añaden puertas a este DAG. Los algoritmos de aritmética de precisión múltiple tienen un coste en bits propio; el teorema cuenta puertas en el modelo v1.


## Apéndice D. Las cien relaciones AM

Los identificadores 0–158 conservan la nomenclatura del circuito original del apéndice C. Aquí designan hojas suministradas: los parámetros, las doce constantes y 145 variables positivas. En los hilos 146 y 149 se suministra la magnitud del valor original negativo. Cada fila representa $w_a+w_b=w_c$ o $w_aw_b=w_c$. Los hilos de parámetros y constantes se interpretan con sus valores fijados. El verificador físico renumera estas hojas según §8 y calcula cada operación en una puerta nueva.

| Relación | Operación | $a$ | $b$ | $c$ | Hilo original |
|---|:---:|---:|---:|---:|---:|
| A001 | × | 48 | 12 | 59 | 59 |
| A002 | + | 49 | 60 | 2 | 60 |
| A003 | + | 0 | 1 | 61 | 61 |
| A004 | × | 61 | 61 | 62 | 62 |
| A005 | + | 62 | 0 | 63 | 63 |
| A006 | + | 63 | 64 | 2 | 64 |
| A007 | × | 2 | 7 | 65 | 65 |
| A008 | × | 3 | 8 | 66 | 66 |
| A009 | + | 47 | 67 | 2 | 67 |
| A010 | × | 9 | 67 | 68 | 68 |
| A011 | + | 47 | 69 | 3 | 69 |
| A012 | × | 10 | 67 | 70 | 70 |
| A013 | + | 47 | 71 | 4 | 71 |
| A014 | + | 48 | 72 | 2 | 72 |
| A015 | × | 72 | 12 | 73 | 73 |
| A016 | + | 63 | 73 | 74 | 74 |
| A017 | + | 11 | 13 | 75 | 75 |
| A018 | + | 14 | 15 | 76 | 76 |
| A019 | × | 50 | 10 | 77 | 77 |
| A020 | × | 3 | 53 | 78 | 78 |
| A021 | × | 2 | 52 | 79 | 79 |
| A022 | + | 51 | 79 | 80 | 80 |
| A023 | + | 80 | 78 | 81 | 81 |
| A024 | × | 14 | 81 | 82 | 82 |
| A025 | + | 10 | 4 | 83 | 83 |
| A026 | × | 55 | 83 | 84 | 84 |
| A027 | × | 56 | 10 | 85 | 85 |
| A028 | + | 85 | 16 | 86 | 86 |
| A029 | × | 4 | 16 | 87 | 87 |
| A030 | + | 87 | 14 | 88 | 88 |
| A031 | × | 4 | 88 | 89 | 89 |
| A032 | + | 89 | 9 | 90 | 90 |
| A033 | × | 4 | 84 | 91 | 91 |
| A034 | + | 91 | 15 | 92 | 92 |
| A035 | × | 4 | 92 | 93 | 93 |
| A036 | + | 93 | 59 | 94 | 94 |
| A037 | × | 54 | 11 | 95 | 95 |
| A038 | + | 9 | 95 | 96 | 96 |
| A039 | × | 3 | 46 | 97 | 97 |
| A040 | + | 97 | 96 | 98 | 98 |
| A041 | × | 48 | 94 | 99 | 99 |
| A042 | + | 90 | 99 | 100 | 100 |
| A043 | + | 48 | 100 | 101 | 101 |
| A044 | × | 100 | 101 | 102 | 102 |
| A045 | × | 17 | 17 | 103 | 103 |
| A046 | × | 18 | 18 | 104 | 104 |
| A047 | × | 102 | 104 | 105 | 105 |
| A048 | × | 4 | 19 | 106 | 106 |
| A049 | × | 100 | 106 | 107 | 107 |
| A050 | + | 47 | 108 | 103 | 108 |
| A051 | × | 20 | 20 | 109 | 109 |
| A052 | × | 21 | 21 | 110 | 110 |
| A053 | × | 108 | 110 | 111 | 111 |
| A054 | + | 47 | 111 | 112 | 112 |
| A055 | × | 100 | 22 | 113 | 113 |
| A056 | + | 17 | 21 | 114 | 114 |
| A057 | × | 114 | 114 | 115 | 115 |
| A058 | + | 47 | 116 | 115 | 116 |
| A059 | × | 23 | 23 | 117 | 117 |
| A060 | × | 24 | 24 | 118 | 118 |
| A061 | × | 116 | 118 | 119 | 119 |
| A062 | + | 47 | 119 | 120 | 120 |
| A063 | × | 21 | 25 | 121 | 121 |
| A064 | × | 26 | 26 | 122 | 122 |
| A065 | × | 27 | 27 | 123 | 123 |
| A066 | × | 116 | 123 | 124 | 124 |
| A067 | + | 47 | 124 | 125 | 125 |
| A068 | + | 47 | 126 | 114 | 126 |
| A069 | × | 126 | 124 | 127 | 127 |
| A070 | + | 48 | 128 | 127 | 128 |
| A071 | × | 127 | 128 | 129 | 129 |
| A072 | × | 29 | 29 | 130 | 130 |
| A073 | × | 30 | 30 | 131 | 131 |
| A074 | × | 129 | 131 | 132 | 132 |
| A075 | + | 47 | 132 | 133 | 133 |
| A076 | × | 118 | 31 | 134 | 134 |
| A077 | × | 26 | 34 | 135 | 135 |
| A078 | + | 135 | 24 | 136 | 136 |
| A079 | × | 24 | 35 | 137 | 137 |
| A080 | + | 100 | 137 | 138 | 138 |
| A081 | × | 36 | 36 | 139 | 139 |
| A082 | × | 37 | 37 | 140 | 140 |
| A083 | × | 116 | 140 | 141 | 141 |
| A084 | + | 47 | 141 | 142 | 142 |
| A085 | × | 100 | 38 | 143 | 143 |
| A086 | + | 90 | 143 | 144 | 144 |
| A087 | + | 37 | 145 | 23 | 145 |
| A088 | + | 17 | 146 | 21 | 146 |
| A089 | × | 146 | 146 | 147 | 147 |
| A090 | + | 147 | 148 | 116 | 148 |
| A091 | × | 146 | 37 | 149 | 149 |
| A092 | + | 149 | 150 | 36 | 150 |
| A093 | × | 148 | 41 | 151 | 151 |
| A094 | × | 4 | 40 | 152 | 152 |
| A095 | + | 151 | 152 | 153 | 153 |
| A096 | × | 57 | 43 | 154 | 154 |
| A097 | + | 58 | 155 | 154 | 155 |
| A098 | × | 155 | 152 | 156 | 156 |
| A099 | + | 156 | 157 | 148 | 157 |
| A100 | + | 157 | 158 | 152 | 158 |

A estas cien relaciones se añaden los 28 pares del apéndice A, con exactamente los mismos identificadores. El artefacto [MOSAICO-100-AM.json](artefactos/MOSAICO-100-AM.json) los incorpora. Su [materialización AM-v1](artefactos/MOSAICO-100-AM-v1.json) contiene las cien puertas independientes y las 128 comparaciones.
