# Revisión crítica de MOSAICO-100, manuscrito español v0.3

**Revisor:** Claude (Opus 5.5, Anthropic) · **Fecha:** 27 nov 2026
**Objeto:** `03_Articulo/MOSAICO-100/es/v0.3/`, leída en la bóveda en modo de lectura y sin modificarla.

**Material leído:**
- `LEEME.md`, `MOSAICO-100-MANUSCRITO-v0.3.md` (completo) y S1–S6.
- Las fuentes Lean de `certificados/` y los cuatro JSON.
- De `revision/`, sólo después de cerrar mi lectura y como registros técnicos: `REPRODUCIR-AM-V1.md`, `reproducir_am_v1.py`, `VALIDACION-v0.3.json`, `REGISTRO-COMPOSICION-V1.md` y la copia de mi informe anterior.
- No consulté los documentos de `Lectura-especializada-v0.3/` escritos por otros lectores.

**Marcas de evidencia usadas en este informe:**
- **[AHORA]**: comprobado en esta ronda.
- **[REGISTRO]**: conocido por mis registros de la ronda anterior (compilación fría del 26–27 nov; ensayos numéricos), que no repetí.

---

## 1. Dictamen delimitado

**Validez de la demostración escrita.** Leí de nuevo la cadena completa de los teoremas 1 y 2 en v0.3 y la nueva caracterización del lema 5. **No encontré errores matemáticos demostrables** [AHORA]. Los pasos nuevos son correctos: la exclusión de $b$ impar (S2, P5) y la ordenación de hipótesis en §5.3 y §6. En particular:

- **Exclusión de $b$ impar.** La lectura fija $o=Q$ sin usar paridad; da $|o-Q|<1$ porque $o\in[\,Y/B^a,\ Y/B^a+\tfrac12)$ y $|\varepsilon|\le\tfrac14$. Con $b$ impar y $a\ge2$:
  - el término $j=b+1$ existe (porque $2b+2\le\nu$);
  - tiene signo $+$, valor al menos $B^{-2}$ y domina el resto, que es a lo sumo $A_\nu B^{-4}<B^{-2}$;
  - por tanto $\varepsilon>0$, lo que contradice $\varepsilon\le0$.

  El argumento es general y válido. Mis 448 casos numéricos de la ronda anterior [REGISTRO] sólo lo ilustran; no lo sustituyen.
- **Ausencia de circularidad.** La escala ($J=2^k$) se obtiene en la lectura sin paridad. $L$ impar y $P$ par se deducen después de la escala. En la construcción, $R,W,J$ se eligen antes de aplicar el lema 5.
- **Hipótesis del lema 5 en §7.1.** Se cumplen $L\ge3$, $P>0$ y $1<J\le L$, y sus fuentes están identificadas en el texto (l. 250).

**Alcance.**
- Los teoremas 1 y 2 afirman la equivalencia **para cada par $(e,p)$ de positivos** entre emisión y existencia de testigos positivos, con un verificador fijo y el recuento declarado.
- Su versión Lean compiló en mi réplica fría con tres axiomas estándar [REGISTRO]. Los fuentes y JSON de v0.3 son idénticos byte a byte a los que compilé [AHORA].
- El corolario 7 sigue siendo un resultado escrito en su tramo general (compilador de presentaciones), y el texto lo declara con precisión.
- El artículo distingue bien entre verificar una asignación y decidir emisión o demostrabilidad (§1 l. 21; §9 l. 342–346).

**Coste y Jones.** Las dos acotaciones que pedí en v0.2 (constantes gratuitas de tamaño arbitrario; reutilización frente a AM) están incorporadas en el resumen, §2.2 y §11. No hallé afirmaciones de optimalidad, de prioridad ni de equivalencia de modelos.

**Problemas pendientes.** El principal es expositivo: la cota final $m_{\min}\le100$ (§11) se enuncia sin definir $m_{\min}$. Hay además un problema de procedencia: el certificado AM-v1 escrito por el revisor se presenta entre los terminales del proyecto y se apoya en el informe de revisión dentro del cuerpo del artículo.

**Veredicto.** El artículo está en condiciones matemáticas de envío, después de las correcciones imprescindibles de §4, todas de redacción o procedencia y ninguna de prueba.

---

## 2. Incidencias de esta ronda, por importancia

Tipos: **[M]** error matemático demostrado · **[X]** laguna de exposición · **[F]** desacople formal · **[R]** reproducción o procedencia · **[E]** preferencia editorial. No hay ninguna de tipo [M].

### V3-01 [X] $m_{\min}$ no está definido — gravedad **media-alta**
- **Localización:** §11, l. 392–396 («La cota establecida en el modelo fijado es $m_{\min}\le100$. No se demuestra $m_{\min}=100$»).
- **Afirmación:** la desigualdad que resume la contribución.
- **Argumento:** el símbolo no aparece antes en el texto (`grep` [AHORA]). Además, el artículo maneja dos modelos distintos, DAG con reutilización (teorema 1) y relaciones AM independientes (teorema 2), y no precisa:
  - sobre qué se minimiza: verificadores de `Emite` con esta numeración, cualquier representación universal, o un número fijo de testigos;
  - si las comparaciones y el dominio cuentan.

  Tal como está, la frase admite lecturas no equivalentes, y bajo algunas la desigualdad no está establecida. Por ejemplo, la de constantes construidas por puertas, que §11 excluye explícitamente.
- **Corrección mínima:** definir antes de la desigualdad algo como: «$m_{\min}$ = mínimo número de puertas aritméticas de un verificador del tipo de §2.2 (constantes enteras fijas gratuitas, testigos en $\mathbb N_{>0}$, comparaciones y dominio no cobrados) que represente `Emite` para la numeración de §2.1». Indicar además si el mínimo es con reutilización (teorema 1) o sin ella (teorema 2); ambos dan $\le100$.
- **Nota:** este defecto ya estaba en v0.2 y no lo señalé entonces.

### V3-02 [R] Estatuto y procedencia del certificado AM-v1 — gravedad **media**
- **Localización:** §10, tabla de l. 352–362 («La certificación de AM utiliza Lean 4.36.0 y una biblioteca separada. Sus terminales incluyen: … `RevisorClaude.certificado_v1`»); l. 368; S6, fila AM-v1; enlaces del cuerpo a `revision/`.
- **Afirmación:** que `RevisorClaude.certificado_v1` forma parte de la certificación AM del proyecto.
- **Argumento:**
  - El módulo lo escribió y compiló el revisor externo, fuera de la distribución sellada H100-3, con el espacio de nombres `RevisorClaude`. La propia edición declara que no lo recompiló (`VALIDACION-v0.3.json`).
  - El cuerpo del artículo enlaza como evidencia el registro de compilación y el informe del revisor (`revision/…`). En un envío a revista, los informes de revisión no forman parte del artículo.
  - El texto de l. 368 sí distingue quién compiló qué. La tabla de l. 354, en cambio, lo mezcla con los terminales propios.
- **Evidencia nueva [AHORA]:** ejecuté el lanzador `revision/reproducir_am_v1.py` en modo `--recibo`, sobre mi réplica fría existente (Linux, Lean 4.36.0). Comprobó los dos JSON y la fuente, y compiló `ComposicionV1Claude.lean` con salida 0 y los tres axiomas estándar. Reprodujo el mismo objeto (SHA-256 `93022762…3ed8`). Por tanto el lanzador funciona, al menos en ese modo y en Linux. No ensayé el modo `--recompilar`.
- **Corrección mínima, una de dos:**
  - integrar el módulo en la distribución científica con un espacio de nombres del proyecto, crédito explícito de autoría y una compilación del propio proyecto;
  - o mantenerlo como suplemento externo, en una fila separada de la tabla con la leyenda «aportado y compilado por la revisión externa; fuera de H100-3».

  En ambos casos, sustituir los enlaces del cuerpo a `revision/` por una sección de **disponibilidad de datos y código**.

### V3-03 [X] Frases que contradicen la nueva caracterización con $P$ par — gravedad **baja-media**
- **Localización:**
  - manuscrito §6, l. 252: «si la cola tuviera signo positivo, el entero impar próximo **podría** quedar por debajo…; S2 muestra un ejemplo explícito y conserva la hipótesis necesaria»;
  - S2, P4, l. 250: «Este ejemplo no es un contraejemplo al sistema completo; muestra que no se puede omitir la hipótesis par en este argumento de construcción».
- **Argumento:** el lema 5 dice ahora que con $P$ impar **no existe ninguna** solución (l. 222; S2, «Exclusión de b impar»). Estas dos frases conservan la lectura antigua, según la cual la paridad sería sólo una necesidad del método constructivo. El lector puede pensar que existen soluciones con $P$ impar que el argumento no alcanza.

  El ejemplo de S2 ($a=2$, $b=1$, $B=64$) fija $B$ arbitrariamente y no satisface la cota de escala del sistema. Sirve como ilustración del signo de $\varepsilon$, no como instancia.
- **Corrección mínima:** reescribir ambas frases así: «con $P$ impar la cola tiene signo positivo; la ventana de los márgenes no contiene entero alguno y el sistema carece de solución (P5); el ejemplo numérico ilustra el signo de $\varepsilon$».

### V3-04 [X] Restos de redacción del coste — gravedad **baja**
- **Localización:** teorema 2, l. 89: «Comprobar la asignación **requiere** exactamente 44 sumas y 56 productos».
- **Argumento:** el resumen ya dice «utiliza», y §2.2 aclara que «no expresa un mínimo». El enunciado del teorema mantiene «requiere», que sugiere una cota inferior no demostrada.
- **Corrección:** «utiliza».

### V3-05 [X] Notación e hipótesis implícitas — gravedad **baja**
- La tabla §2.3 (l. 64) asigna a $H$ en S2 el sentido «resto de margen». Pero S2, P2 (l. 122) usa $H=(s-1)(u^2-1)$, y el apéndice A usa $H=K_o(G+J)$. **Corrección:** renombrar la $H$ de P2, por ejemplo $\Lambda$, o añadirla a la tabla.
- En §5.3, leer la cifra cero de $d+Rc$ como $d$ requiere $d<R$ (E02), y la unicidad del resto usa $D\le R-1$ (de $R>\Theta$). Ninguna de las dos se cita. **Corrección:** media línea.
- En §10, l. 352 («La etapa original registra Lean 4.35.0. La certificación de AM utiliza Lean 4.36.0») puede leerse como si el teorema 1 sólo estuviera certificado en 4.35. Los párrafos siguientes aclaran que el núcleo de 207 se compiló en 4.36. **Corrección:** decirlo en la misma frase.

### V3-06 [R] Paquete de lectura sin las definiciones que fijan el sentido de los terminales — gravedad **baja** (residuo de R-04)
- **Localización:** `certificados/`; S6.
- **Argumento:** `Certificado100.lean` usa `Fisico100.dag`, `pares`, `asigna`, `valor`, `todos` y `recuento`, y el lema 5 usa `Literal102` con `coef117` y `moduloD`. Ninguna de esas definiciones está en el paquete. Sin la distribución completa, el lector no puede comprobar qué significa el terminal. En la ronda anterior las comprobé en H100-3 [REGISTRO].
- **Corrección:** añadir un extracto de esas definiciones, o un apéndice breve que las cite literalmente con su ruta y hash.

### V3-07 [R] Referencias de ejecución ambiguas — gravedad **baja**
- Apéndice B, l. 574: «Desde la raíz del paquete, `python … H100-2.4/auditores/B/auditar.py`» se refiere a la raíz de H100-3, no al paquete de manuscrito.
- `verificar_manuscrito.py` necesita la carpeta completa, incluidos `revision/` y la hoja editorial.
- **Corrección:** precisar «raíz de la extracción H100-3».

### Mejoras opcionales (sin gravedad)
- **O-a.** Con la nueva caracterización, la paridad de $P$ en la dirección de lectura ya sale del lema 5. La deducción «$L$ impar, $P$ par» de §6 (l. 254) sigue siendo necesaria para el paso $(L-1)\mathbin{\&}P=0 \Leftrightarrow L\mathbin{\&}P=0$. Conviene decirlo para que el lector no vea redundancia.
- **O-b.** Marcar en el propio enunciado del lema 5 qué parte está en Lean (lectura sin paridad; construcción bajo paridad) y cuál es sólo escrita (necesidad de la paridad). Hoy esa distinción está en el párrafo siguiente (l. 224).
- **O-c.** Formalizar la exclusión de $b$ impar. Es un lema corto sobre `Literal102` que haría certificable la caracterización completa.
- **O-d.** El texto que acompaña al lema 6 dice que «la tabla completa de puertas permite verificar» todos los signos. Podría citar el terminal `H100AM.positividad`, que lo hace formalmente.

---

## 3. Estado de mis doce incidencias anteriores

Evaluado contra el texto de v0.3, no contra respuestas editoriales.

| Inc. v0.2 | Estado en v0.3 | Dónde | Observación |
|---|---|---|---|
| R-01 constantes gratuitas | **Corregida** | Resumen l. 7; §2.2 l. 48; §11 l. 386 | Retirados «cubre el alcance» y «comparabilidad sustancial»; declarado el modelo |
| R-02 reutilización / medida de 1978 | **Corregida** | §2.2 l. 48 (232 y 191); §11 l. 386 | Coinciden con mis recuentos [REGISTRO] |
| R-03 terminal AM-v1 | **Incorporada**, con salvedad | §10 l. 362, 368; S6 | Ver V3-02 (procedencia y estatuto) |
| R-04 definiciones fuera del paquete | **Parcial** | §10; S6 | Ver V3-06 |
| R-05 compilador multicinta | **Correctamente acotada**; obligación abierta | S3 «Precisión de interfaz»; S5 l. 5; §9 l. 346 | Fuera del kernel, como se declara |
| R-06 código 0 | **Corregida en prosa** | §9 l. 334; S3 | No formalizada (declarado) |
| R-07 caracterización con $P$ par | **Incorporada y correcta** | Lema 5 l. 222; S2 «Exclusión de b impar» | Restos contradictorios: V3-03 |
| R-08 orden y notación | **Parcial** | §2.3; §5.3 l. 190 | Residuos: V3-05 |
| R-09 «requiere»; comparaciones y dominio | **Parcial** | Resumen; §9 l. 344 | Teorema 2 conserva «requiere»: V3-04 |
| R-10 «nueve copias» | **Corregida** | S6 l. 3 | — |
| R-11 regresión (501196, 4194305) | **Corregida** | §10 l. 380 | Formulada como corolario de `espurio` + `emision` |
| R-12 regeneración de la tabla | **Pendiente, declarada** | Apéndice B l. 539; hoja editorial | Documental; no afecta la validez |

---

## 4. Correcciones imprescindibles antes del envío

1. **Definir $m_{\min}$** y el modelo sobre el que se minimiza (V3-01).
2. **Procedencia del certificado AM-v1** (V3-02):
   - separarlo en la tabla de §10 o integrarlo en la distribución con autoría y espacio de nombres propios;
   - reemplazar los enlaces del cuerpo a `revision/` por una declaración de disponibilidad de datos y código.
3. **Armonizar §6 l. 252 y S2 l. 250 con la caracterización** «sin solución para $P$ impar» (V3-03).
4. **Cambiar «requiere» por «utiliza»** en el enunciado del teorema 2 (V3-04).

Las demás (V3-05 a V3-07 y O-a a O-d) son mejoras recomendables.

---

## 5. Límites de esta lectura

**Comprobado ahora [AHORA]:**
- Lectura completa del manuscrito y de los suplementos modificados (S2, S3, S5, S6).
- Identidad byte a byte de los cuatro JSON y de las once fuentes con los que compilé. `ComposicionV1Claude.lean` es mi fuente sin cambios.
- `diff` propio v0.2 → v0.3: los apéndices A–D no cambian. S1 y S4 son idénticos a los revisados.
- Ejecución del lanzador AM-v1 en modo `--recibo`.

**Conocido por registros [REGISTRO], no repetido:**
- La compilación fría de 207 + 10 módulos y los axiomas de los terminales.
- Las comprobaciones numéricas de la ronda anterior: constantes, bandas, ROM y casos de S2.

**No hecho:**
- No ejecuté `--recompilar` del lanzador.
- No verifiqué las referencias [4]–[6].
- No regeneré la tabla de fichas.
- No releí en detalle S1 y S4, que no cambiaron.
- No pude leer `revision/RESPUESTA-CLAUDE-v0.3.md`, porque mi entorno bloqueó el acceso a ese archivo. Mi evaluación de las doce incidencias se basa sólo en el texto de v0.3, como pedía el encargo.
- No consulté los informes de otros lectores en `Lectura-especializada-v0.3/`.

**Lo que no se infiere:** ninguna comprobación finita mencionada sustituye una prueba general. La validez de la exclusión de $b$ impar descansa en el argumento escrito de S2, que verifiqué paso a paso.
