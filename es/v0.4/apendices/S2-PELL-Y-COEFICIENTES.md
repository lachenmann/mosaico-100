# S2. Relaciones de Pell, extracción de un coeficiente y escala binaria

Versión revisada 0.4. Este texto desarrolla P1–P5 de la edición anterior sin modificar E12–E28, las constantes o las fuentes Lean. Las afirmaciones analíticas expuestas aquí son una revisión de la prueba escrita; no se presentan como una compilación nueva del asistente.

## P0. Interfaz, dominios y notación

Sean $L,P,J$ enteros con

$$L\ge3,\qquad P>0,\qquad1<J\le L.$$

Pongamos $n=L$, $m=L+2P$, $a=n-1$, $b=P$ y $\nu=m-1=a+2b$. Por tanto $a\ge2$, $b>0$ y $3\le n<m$. E12–E28 son las diecisiete igualdades del apéndice A del [manuscrito](../MOSAICO-100-MANUSCRITO-v0.4.md), con sus 29 coordenadas $z_0,\ldots,z_{28}$ positivas. Allí se denominan $s_0,\ldots,s_{28}$; aquí usamos $z_i$ para cotejarlas con Lean.

Demostraremos:

- **Lectura:** si existen las coordenadas, $J$ es potencia de dos y $a\mathbin{\&}b=0$.
- **Construcción:** si $b$ es par, $J$ es potencia de dos y $a\mathbin{\&}b=0$, existen las coordenadas.

En el dominio común $a\ge2$, se añade la necesidad de $b$ par demostrada en P5. Por tanto las tres condiciones —paridad, disjunción y escala— caracterizan la existencia. No se supone $b$ par para obtener primero la escala en la lectura. La cota $a\ge2$ coincide con la hipótesis de `H23.Puerto.reflejado_completo`; el teorema de lectura formal acepta incluso $a>0$. Restringir aquí ambas direcciones al dominio común no elimina ninguna instancia exterior: en MOSAICO, $L>J\ge R>\Theta>4$.

Las letras de este suplemento son locales. $t=z_0$ es una base de Pell, $Y=z_4$, $s=t+Y$, $B=2t$ y $\mu=4tY-1$. No son el cociente exterior $t$, el número de sitios $N$, la cota de colores $M=461$ ni el hilo denominado $B$ en el apéndice A. Este último se identifica explícitamente en P3.

## P1. Soluciones positivas de Pell y divisibilidad de índices

Para $s\ge2$, definamos los pares enteros por

$$(X_0(s),Y_0(s))=(1,0),$$

$$(X_{i+1}(s),Y_{i+1}(s))=(sX_i(s)+(s^2-1)Y_i(s),\ X_i(s)+sY_i(s)).$$

La multiplicación de pares

$$(x,y)(u,v)=(xu+(s^2-1)yv,\ xv+yu)$$

multiplica las normas $x^2-(s^2-1)y^2$. Por inducción, cada par definido tiene norma uno. Sus dos coordenadas son positivas para $i>0$, $X_i>Y_i$, y $Y_i$ crece estrictamente. Además $X_{i+1}\ge sX_i$, luego $X_i\ge s^i$, y $Y_1=1$, $Y_2=2s$.

### Clasificación por descenso

Sea $x^2-(s^2-1)y^2=1$ con $x,y>0$. Se tiene

$$(s-1)y<x\le sy.$$

La segunda desigualdad sigue de $x^2=(s^2-1)y^2+1\le s^2y^2$, pues $y\ge1$; la primera se obtiene comparando cuadrados. Multiplicar por $(s,-1)$ produce

$$(x',y')=(sx-(s^2-1)y,\ sy-x).$$

El primer componente es positivo: $(sx)^2-((s^2-1)y)^2=s^2+(s^2-1)y^2>0$. El segundo cumple $0\le y'<y$ y la norma permanece uno. Repitiendo se llega a $y'=0$, donde la positividad fuerza $x'=1$. Invertir los pasos muestra que $(x,y)=(X_i,Y_i)$ para algún $i>0$. La monotonía de $Y_i$ da unicidad.

La norma implica $\gcd(X_i,Y_i)=1$. Las fórmulas de composición dan las coordenadas de índices sumados; para un índice negativo se toma $(X_i,-Y_i)$.

### Divisibilidad fuerte

Fijemos $i>0$ y $y=Y_i(s)$. La expansión de la potencia $k$ del par $(X_i,y)$ da

$$Y_{ki}(s)\equiv kX_i(s)^{k-1}y\pmod{y^2}.$$

En particular $y\mid Y_{ki}$. Para $j=ki+r$, $0\le r<i$, la composición da

$$Y_j\equiv X_{ki}Y_r\pmod y.$$

Como $X_{ki}^2\equiv1\pmod y$, el primer factor es una unidad. Por $0\le Y_r<Y_i=y$, resulta

$$Y_i(s)\mid Y_j(s)\iff i\mid j.$$

Si $y^2\mid Y_j$, primero $i\mid j$ y luego la congruencia anterior y la coprimalidad obligan a $y\mid j/i$. En particular $y\mid j$.

### Congruencias en la base

Las coordenadas son polinomios enteros en la base, por la recurrencia. Al evaluarlas en uno se obtiene $X_i(1)=1$, $Y_i(1)=i$. Por tanto, si $s\equiv1\pmod d$, entonces

$$X_i(s)\equiv1\pmod d,\qquad Y_i(s)\equiv i\pmod d.$$

También $Y_i(-s)=(-1)^{i-1}Y_i(s)$ para $i>0$. Estas identidades explican los cambios de base usados abajo.

## P2. Ancla de un índice acotado

Sean $s\ge2$, $1\le k\le s$ y $y\ge k$. Considérense dos puntos positivos $(x,y),(u,v)$ de norma uno en base $s$, una divisibilidad $v=y^2h$ con $h>0$ y un punto positivo $(d,z)$ de norma uno en base

$$\beta=(s-1)(u^2-1)-1,$$

con

$$z=y+u q=k+y r,\qquad q,r>0.$$

Estas condiciones fuerzan $(x,y)=(X_k(s),Y_k(s))$ y se pueden satisfacer para ese par.

### Lectura del índice

Sean $i,j,\ell$ los índices de los tres puntos. La base $\beta\ge2$: en el caso mínimo $s=2,u\ge2$ se obtiene ya $(s-1)(u^2-1)-1\ge2$. Tenemos

$$\beta\equiv-s\pmod u,\qquad\beta\equiv-1\pmod y.$$

La segunda congruencia usa $u^2-1=(s^2-1)v^2$ y $y\mid v$. P1 da además $y\mid j$ a partir de $y^2\mid Y_j(s)=v$.

En módulo $u=X_j(s)$, el punto de índice $2j$ es $(-1,0)$: su primera coordenada es $2u^2-1$ y la segunda $2uv$. Traslaciones por $2j$ y reflexión del índice reducen $\ell$ a un $d_0$ con $0\le d_0\le j$ y

$$\ell\equiv\pm d_0\pmod{2j},\qquad Y_\ell(s)\equiv\pm Y_{d_0}(s)\pmod u.$$

Como el cambio de base de $s$ a $-s$ sólo cambia un signo, $z\equiv y\pmod u$ implica $y\equiv\pm Y_{d_0}(s)\pmod u$.

Si $y>1$, entonces $v\ge y^2\ge2y$, $Y_{d_0}\le v$ y

$$u>\sqrt3\,v>\frac32v\ge v+y.$$

Por tanto la congruencia negativa es imposible y la positiva implica igualdad de enteros: $Y_{d_0}=y$. La unicidad de P1 da $d_0=i$. Reducir módulo $y$ en $z\equiv Y_\ell(-1)\equiv\pm\ell$ proporciona

$$k\equiv\pm i\pmod y,$$

pues $y\mid j$.

Como $y>1$, el índice $i\ge2$. Entonces $y=Y_i(s)\ge2s$ y $y\ge2i$. La segunda cota parte de $Y_2=2s\ge4$ y continúa porque $Y_{r+1}(s)=X_r(s)+sY_r(s)\ge2Y_r(s)$ para $r\ge1$ y $s\ge2$. Así $1\le i,k\le y/2$. La congruencia positiva fuerza $i=k$; la negativa sólo puede ocurrir si $i+k=y$, lo que en ese intervalo también fuerza $i=k=y/2$. Si $y=1$, la clasificación da $i=1$ y $1\le k\le y$ da $k=1$.

### Construcción del ancla

Supongamos ahora $y=Y_k(s)$. Elijamos $j=ky$. La congruencia de potencia de P1, aplicada al punto de índice $k$ elevado a la potencia $y$, hace $v=Y_j(s)$ múltiplo de $y^2$. Tomemos $u=X_j(s)$ y definamos $\beta$ como antes.

Elijamos

$$\ell=\begin{cases}4j+k,&k\text{ impar},\\4j-k,&k\text{ par}.\end{cases}$$

El punto de índice $4j$ es $(1,0)$ módulo $u$. Usando la reflexión y $Y_\ell(-s)=(-1)^{\ell-1}Y_\ell(s)$, se obtiene $Y_\ell(\beta)\equiv y\pmod u$. Como $y\mid j$, la congruencia $\beta\equiv-1\pmod y$ da además $Y_\ell(\beta)\equiv k\pmod y$.

Se cumple $\ell>y,k$ y $Y_\ell(\beta)\ge\ell$. Por tanto los cocientes $q=(Y_\ell(\beta)-y)/u$ y $r=(Y_\ell(\beta)-k)/y$ son enteros estrictamente positivos. Esto verifica todas las condiciones del ancla. Su discriminante es $\beta^2-1=\Lambda(\Lambda-2)$ con $\Lambda=(s-1)(u^2-1)$, forma que utiliza E19.

## P3. Identificación de los puntos del sistema físico

E12–E13 dan un punto $(t,h)=(z_0,z_1)$ en base $m+1$, con $h=mJz_2$. Por positividad $t\ge2$. La congruencia $Y_i(m+1)\equiv i\pmod m$ muestra que su índice es un múltiplo positivo de $m$. En consecuencia

$$t\ge(m+1)^m,\qquad t\equiv1\pmod m.$$

E14 presenta el punto $(z_3,Y)$ en base $t$, con $Y=z_4=mz_5\ge m$. Sea $s=t+Y$. En base $s$, E16–E22 contienen el ancla P2 con

$$(x,y)=(z_6,z_7),\quad(u,v)=(z_9,z_{10}),\quad(d,z)=(z_{12},z_{13}),\quad k=m.$$

E17 da $y=Yz_8\ge m$. E18 identifica $u^2-1=(s^2-1)v^2$. Por ello el hilo $B$ del apéndice A vale exactamente

$$(s-1)(s^2-1)v^2=(s-1)(u^2-1)=H,$$

como exige E19; no se reemplaza un discriminante por una mera semejanza de fórmulas. Las restantes ecuaciones son $v=y^2z_{14}$ y las dos congruencias con cocientes positivos. P2 se aplica y fija $y=Y_m(s)$.

Escribamos $Y=Y_i(t)$. La congruencia $t\equiv1\pmod m$ y $m\mid Y$ implican $m\mid i$. Por otra parte, $s\equiv t\pmod Y$ y $Y\mid Y_m(s)$ implican $Y\mid Y_m(t)$. La divisibilidad fuerte de P1 da $i\mid m$. Luego

$$i=m,\qquad Y=Y_m(t).$$

Para el punto corto, E23–E25 dan una norma positiva en base $s$ con segunda coordenada $V=z_{20}$, $V\equiv n\pmod m$ y $0<V<z_6=X_m(s)$. Si su índice es $r$, la desigualdad $Y_{m+1}(s)=X_m(s)+sY_m(s)>X_m(s)$ fuerza $1\le r\le m$. Como $s\equiv1\pmod m$, resulta $r\equiv n\pmod m$. El intervalo $1\le n<m$ hace única la posibilidad $r=n$. Así

$$z_{19}=X_n(s),\qquad z_{20}=Y_n(s).$$

No se identifica el índice del primer punto de base $m+1$ con el índice $m$ del punto de base $t$. Sólo el segundo queda fijado exactamente; el primero se elige suficientemente grande en la construcción.

## P4. Un resto determina una potencia y la escala

Pongamos $B=2t$. Con $F_r=Y_{r+1}(t)$, la recurrencia es

$$F_0=1,\quad F_1=B,\quad F_{r+2}=BF_{r+1}-F_r.$$

Por inducción y la identidad de Pascal,

$$F_r=\sum_{j=0}^{\lfloor r/2\rfloor}(-1)^j\binom{r-j}{j}B^{r-2j}.$$

La suma $A_r$ de los valores absolutos de los coeficientes cumple $A_0=A_1=1$ y $A_{r+2}=A_{r+1}+A_r$, luego $A_r\le2^r$. Como $r=\nu=m-1$ y $t\ge(m+1)^m\ge2^m$,

$$B\ge4\cdot2^\nu.$$

Separando el término principal de $Y=F_\nu$ se obtiene

$$|Y-B^\nu|\le A_\nu B^{\nu-2},\qquad Y\ge\frac34B^\nu.$$

Aquí $\nu\ge2$ y el caso sin cola sólo mejora la desigualdad. Para

$$\mu=(s^2-1)-(t-Y)^2=4tY-1=2BY-1$$

se deduce $\mu>B^n$, pues $\nu+1=m>n$.

La sucesión

$$S_r=X_r(s)+(B-s)Y_r(s)$$

arranca en $S_0=1$, $S_1=B$ y satisface $S_{r+2}=2sS_{r+1}-S_r$. La identidad

$$2sB-B^2-1=\mu$$

da por inducción $S_r\equiv B^r\pmod\mu$. Además $S_2=\mu+B^2$ y $S_r$ es positiva y creciente: desde dos términos positivos consecutivos crecientes, la recurrencia con $s\ge2$ conserva esas propiedades. En particular $S_n>\mu$.

E26–E28 dicen

$$S_n=\mu z_{24}+T,\quad T=Jz_{23},$$

$$H=\mu-(4z_{26}-3)T=z_{27}>0,\qquad T-H=z_{28}>0.$$

Como $z_{26}\ge1$ y $T>0$, la primera desigualdad da $T<\mu$. La unicidad del resto, junto con $0<B^n<\mu$, fuerza

$$T=B^n.$$

De la norma E12 y $J\mid h$ se obtiene $t^2\equiv1\pmod J$. Por tanto $\gcd(t,J)=1$. La divisibilidad $J\mid(2t)^n$ implica $J\mid2^n$, luego $J$ es potencia de dos. Este paso no utiliza que $b=P$ sea par.

## P5. El entero próximo y la paridad binomial

Como $\nu=a+2b$, separemos la expansión de $Y$ en los términos de grado al menos $a$:

$$Q=\sum_{j=0}^{b}(-1)^j\binom{\nu-j}{j}B^{2(b-j)},\qquad\epsilon=\frac{Y}{B^a}-Q.$$

$Q$ es entero. Todos sus términos salvo el último son pares, porque $B$ es par. En consecuencia

$$Q\equiv\binom{a+b}{b}\pmod2.$$

Los términos de $\epsilon$ tienen grados normalizados $-2,-4,\ldots$. Por la cota de coeficientes,

$$|\epsilon|\le\frac{A_\nu}{B^2}\le\frac14.$$

En el anillo de polinomios sobre $\mathbb F_2$, los cuadrados sucesivos dan $(1+x)^{2^r}=1+x^{2^r}$. Factorizar según los bits de $a+b$ muestra que el coeficiente de $x^b$ es uno exactamente cuando los bits de $b$ están contenidos en los de $a+b$. Esto equivale a ausencia de acarreo al sumar $a,b$: si hubiera acarreo, en su primera posición ambos bits serían uno y el bit de la suma sería cero. Así

$$Q\text{ impar}\iff a\mathbin{\&}b=0.$$

### Lo que fuerzan los márgenes

Sea $o=2z_{26}-1$, impar positivo. Usando $\mu=2BY-1$ y $T=B^{a+1}$,

$$H=T+2(BY-To)-1.$$

Las desigualdades $0<H<T$ implican

$$1-T<2(BY-To)<1.$$

El término central es entero; en particular es no positivo. Se sigue

$$-\frac12<\frac{Y}{B^a}-o\le0.$$

Como $Q$ ya está a distancia a lo sumo $1/4$ de $Y/B^a$, se tiene $|o-Q|<3/4$; como ambos son enteros, $o=Q$. Luego $Q$ es impar y se obtiene la disjunción de bits. Esto completa la dirección de lectura.

### Exclusión de b impar

Si $b$ es impar, el índice $b+1$ está presente en la cola, pues $a\ge2$ implica $b+1\le\lfloor\nu/2\rfloor$. Su signo es positivo y su coeficiente binomial es al menos uno. Ese término es por tanto al menos $B^{-2}$. La suma absoluta de los posteriores es a lo sumo $A_\nu B^{-4}<B^{-2}$, usando la cota de escala anterior. Se deduce $\epsilon>0$.

Pero los márgenes ya demostraron $o=Q$ y $Y/B^a-o\le0$, es decir $\epsilon\le0$. La contradicción excluye toda solución con $b$ impar en el dominio de P0. Esta deducción escrita no amplía los terminales Lean existentes a un enunciado nuevo de paridad.

### Construcción de los márgenes cuando b es par

Si $b$ es par, el primer término omitido de la expansión de $Y/B^a$ tiene signo $(-1)^{b+1}=-1$. Su valor absoluto es al menos $B^{-2}$. Los posteriores, si existen, tienen magnitud conjunta a lo sumo $A_\nu B^{-4}<B^{-2}$. Por tanto $\epsilon\le0$; si no hay términos omitidos, $\epsilon=0$.

Si además $a\mathbin{\&}b=0$, $Q$ es impar. La cota inferior de $Y$ y el error muestran $Q>0$. Se puede elegir

$$z_{26}=\frac{Q+1}{2},\qquad H=T+2T\epsilon-1.$$

Entonces

$$\frac T2-1\le H\le T-1.$$

Como $T>2$, $H$ y $T-H$ son enteros estrictamente positivos. Son exactamente $z_{27},z_{28}$. La positividad del cociente $z_{24}$ sigue de $S_n>\mu$, $T<\mu$ y la congruencia; la de $z_{23}$ se verifica en P6.

La hipótesis de paridad tiene una función precisa. Por ejemplo, tome $a=2$, $b=1$, $B=64$. Aunque $a\mathbin{\&}b=0$ y $Q=B^2-3$ es impar, se tiene $\epsilon=B^{-2}>0$. Con $T=B^3$, los márgenes propuestos dan $H=T+2B-1>T$. Este cálculo ilustra el signo positivo de la cola. No es una instancia del sistema completo: no satisface su cota de escala. La exclusión general de toda solución con $b$ impar en el dominio de P0 ya quedó demostrada arriba y no se deduce de este ejemplo.

## P6. Construcción de todas las coordenadas y aplicación exterior

Supónganse $b$ par, $a\mathbin{\&}b=0$ y $J=2^j$, $1<J\le n$. En base $m+1$, empiece con el punto de índice $m$. Su segunda coordenada es divisible por $m$. Duplique el índice $j$ veces; la identidad de duplicación multiplica cada vez esa coordenada por $2X_i$, de modo que queda divisible por $mJ$. El primer punto $(t,h)$ satisface E12–E13 con cociente positivo.

Elija $Y=Y_m(t)$ y su primera coordenada para E14. Como $t\equiv1\pmod m$, $m\mid Y$, dando el cociente positivo de E15. Ponga $s=t+Y$ y tome el punto de índice $m$ en esa base. Su segunda coordenada $y=Y_m(s)$ es divisible por $Y$, pues $s\equiv t\pmod Y$ y $Y_m(t)=Y$. El ancla P2, con $k=m$, produce sus puntos y los cocientes positivos de E18–E22, incluidos $v/y^2$ y las dos congruencias.

Tome el punto corto de índice $n$ en base $s$. Su segunda coordenada $V=Y_n(s)$ satisface $V\equiv n\pmod m$, ya que $s\equiv1\pmod m$, y $V>n$ por $n\ge3$. Por tanto el cociente de E24 es positivo. Como $n<m$, $V\le Y_m(s)<X_m(s)$ y el margen E25 también es positivo.

Por $2^j=J\le n$ se tiene $j\le n$, luego $J\mid B^n$. Ponga $T=B^n$ y $z_{23}=T/J>0$. Los resultados P4–P5 proporcionan el cociente positivo $z_{24}$ y las tres coordenadas de redondeo. Las cuatro coordenadas sin uso $z_{11},z_{15},z_{16},z_{25}$ pueden fijarse en uno. Esto agota las 29 coordenadas del sistema.

En la aplicación exterior, las ecuaciones $R\mid W\mid J$ y la lectura $J=2^j$ hacen pares $R,W,J$. La igualdad $G_w(R-1)=W-1$ hace impar a $G_w$. De las expresiones empaquetadas se sigue que $L$ es impar y $P$ par. Como restar uno a un impar sólo borra su bit bajo, ausente en $P$,

$$(L-1)\mathbin{\&}P=0\iff L\mathbin{\&}P=0.$$

Para la vuelta exterior se eligen esas potencias de dos desde el comienzo y se construyen los tres pares disjuntos; por tanto $P$ ya es par cuando se aplica la construcción de este suplemento. No se introduce una hipótesis que dependa circularmente de la existencia de sus propios testigos.
