# Revisión independiente de MOSAICO-100, manuscrito v0.2 — informe completo (fases 1 y 2)

**Revisor:** Claude (Opus 5.5, Anthropic). **Fechas:** fase 1, 26 nov 2026; fase 2, 26–27 nov 2026.
**Objeto:**
- Fase 1: paquete de lectura `050de12c-MOSAICO-100-v0.2-REVISION-EXTERNA.zip`.
- Fase 2: distribución `H100-3-REPRODUCIBLE.zip` (SHA-256 `3932b818…6ccba`).

**Independencia.** No consulté el informe del otro revisor. Los dictámenes y auditorías internos (A–E) presentes en la distribución no se usaron como evidencia; sólo ejecuté sus scripts de receta sin modificarlos.

**Separación de evidencias.** En este informe:
- **[COMPILADO]** significa que lo compiló Lean 4.36.0 en mi entorno durante esta revisión.
- **[LOG]** significa que sólo consta en registros suministrados.
- **[MIO]** significa una comprobación propia, sea Python, C o Lean escrito por mí.

---

## 0. Dictamen breve

1. **Teorema 1.** La receta fría compiló desde una biblioteca vacía los 207 módulos del núcleo, con salida 0 y sin `sorry` [COMPILADO]. Compilé además mis controles propios: ningún terminal depende de axiomas distintos de `propext`, `Classical.choice` y `Quot.sound`.
   - El tipo de `H23.Terminal.certificado` afirma exactamente el teorema 1: un único vector `w : Fin 45 → Positivo` para las 28 igualdades, el orden del DAG y el recuento (28, 16, 56).
   - En la fase 1 no encontré errores matemáticos en la prueba escrita.
2. **Teorema 2.** Los diez módulos adicionales compilaron con salida 0 [COMPILADO]. Además cerré yo la composición AM-v1 ↔ emisión que faltaba (antigua R-03). Lo hice con un teorema Lean nuevo, `RevisorClaude.certificado_v1`, que compila con los mismos tres axiomas [COMPILADO, MIO].
3. **Corolario 7.** El tramo formal compila. El compilador general de presentaciones a programas v1 sigue fuera del kernel (R-05).
4. **Comparación con Jones.** Necesita las dos acotaciones de modelo de coste (R-01 y R-02). La compilación no cambia este punto.
5. **ROM.** Simulé 1.261 casos sobre 508 programas distintos:
   - 594 aceptados, todos con emisión en la referencia;
   - 491 rechazados, ninguno con emisión;
   - 176 inconclusos por presupuesto, ninguno con emisión conocida;
   - 0 desbordados.

   **Corrección a mi fase 1.** Allí informé «249/249 coincidencias», pero sólo una de esas era un caso positivo. La batería positiva de esta fase (593 aceptaciones) corrige esa debilidad.

**Dictamen delimitado.** Con la evidencia de ambas fases, los teoremas 1 y 2 están **demostrados en Lean 4.36.0 bajo los tres axiomas estándar, en mi reproducción fría en Linux**. Su prueba escrita no presenta errores que yo haya detectado. El corolario 7 conserva un tramo general no mecanizado. La comparación histórica requiere acotación.

---

## 1. Material y herramientas

### 1.1. Fase 1 (sin cambios respecto de la entrega anterior)
- **Lectura completa:** `LEEME-REVISION.md`, el manuscrito con sus apéndices A–D, los suplementos S1–S3, S5 y S6, la tabla de S4 y las 17 fuentes Lean del paquete de lectura.
- **Fuentes primarias:**
  - Jones 1978, p. 338;
  - Jones 1980, p. 862;
  - Jones 1982, pp. 552–553.
- **No leídas:** las referencias [4]–[6].
- **Comprobaciones propias** (`scripts/verif1–9.py` y `rom.c`):
  - hashes;
  - reconstrucción de constantes;
  - identidad polinómica de E01–E28;
  - lectura de bandas con las constantes reales;
  - pruebas de S2;
  - derivación de AM y AM-v1;
  - decodificador;
  - ROM.

### 1.2. Fase 2
- **Aislamiento:** el ZIP se copió a un directorio propio y se dejó de sólo lectura; se extrajo en otro directorio. Lean 4.36.0 se instaló desde el binario oficial (`lean-4.36.0-linux.zip`, SHA-256 `92a996be…902a`) en una carpeta propia, sin elan y sin tocar el sistema.
- **Inalterabilidad comprobada [MIO]:** comparé las 2.175 huellas tomadas antes de empezar.
  - 0 archivos originales modificados o ausentes.
  - 627 archivos nuevos, todos dentro de carpetas `replica-paquete-*` o `replicas/paquete-*` creadas por la receta.
  - El ZIP original conserva su huella.
- **Herramientas ejecutadas:**
  - `REPRODUCIR-PAQUETE.py` en modo integridad y en modo `--recompilar`;
  - dos archivos de control Lean míos;
  - un comparador de enunciados entre copias reducidas y fuentes históricos;
  - dos baterías nuevas de la ROM.
- **Documentación:** todos los comandos están en `fase2/COMANDOS.md`.

---

## 2. Resultados de la reproducción formal

### 2.1. Receta fría

| Paso | Resultado | Evidencia |
|---|---|---|
| Integridad del paquete | 2.174 archivos íntegros; cinco sellos; 580 insumos; AM 44/56/145/128; 1.589 del manifiesto H100-3 | ejecución del script (sin Lean) |
| Intento 1 (`--trabajos 2`) | `Circuito` muerto por falta de memoria (salida −9) | `RECOMPILAR-intento1-trabajos2-OOM.log` |
| Intento 2 (`--trabajos 1`) | Igual: el proceso tocó el límite de 6 GiB del cgroup | `RECOMPILAR-intento2-trabajos1-OOM.log` |
| Remedio | 20 GiB de swap en el contenedor; no se tocó ningún archivo del paquete | `COMANDOS.md` §4 |
| Intento 3 (`--trabajos 1`) | **207 de 207 con salida 0**; ningún módulo con `sorryAx`; `ControlNucleoE` con salida 0; axiomas de la clausura = {`Classical.choice`, `Quot.sound`, `propext`} | `ACTA.json`, `CONTROL.json` [COMPILADO] |
| Diez módulos adicionales | Todos con salida 0. Axiomas: `ExtremoA` y `AMVerificadorV1` sólo dependen de `propext`; los otros ocho, de los tres | `COMPILACION-ADICIONALES.json` [COMPILADO] |
| Manifiestos al final | Íntegros | `RECOMPILAR.log` |

**Tiempos y memoria:**
- El total de los 207 módulos fue de 7.606 s de reloj, con swap.
- `Circuito` tardó 3.684 s; consta 992 s en el registro histórico de Windows [LOG].
- Le siguen `H2Candidato` (1.006 s) y `Constantes21` (618 s).
- El pico de RSS de `Circuito` alcanzó el límite de 6,19 GB, con unos 8,7 GB adicionales en swap.

**Identidad binaria:** 198 de los 207 objetos son idénticos byte a byte a los distribuidos (Windows), incluido `Circuito`. Los nueve que difieren son `H2Fichas`, `Calendario115`, `A2Transporte`, `C21Bordes`, `Recorrido104`, `MontajePerfil`, `Operacion104`, `Especial` y `H2EspecialR`. Esto no afecta la validez, porque cada uno se compiló aquí desde su fuente con salida 0, pero confirma la advertencia del README: `--validar-adicionales` contra los objetos distribuidos sólo sirve en Windows.

### 2.2. Axiomas de los terminales (control propio `ControlRevisorClaude.lean`, salida 0) [COMPILADO, MIO]

| Terminal | Axiomas |
|---|---|
| `H23.Terminal.certificado`, `H23.Terminal.emision` | propext, Classical.choice, Quot.sound |
| `H23.Fisico100.coste` | propext |
| `H23.Fisico100.orden` | ninguno |
| `H23.Puerto.reflejado_sonido`, `reflejado_completo` | los tres |
| `H100AM.certificadoAM`, `misma_emision`, `positividad`, `indice_exacto` | los tres |
| `H100AM.mismas_constantes` | propext |
| `H100AMV1E.equivalencia` | propext |
| `H100AMV1E.cuenta` | ninguno |
| `H103.A.teoremaPublicoAM`, `H24.Puente.certificadoDeduccion`, `H24.Puente.canalPrivado` | los tres |
| `H103.A.emite_iff_replay` | propext |
| `RevisorClaude.emision_v1`, `RevisorClaude.certificado_v1` (míos, §2.4) | los tres |

**Exploración de construcciones peligrosas [MIO].** No hay `sorry`, `admit`, `native_decide` ni `axiom` en los 207 fuentes ni en los diez adicionales. Tampoco aparecen `opaque`, `unsafe`, `implemented_by`, `extern` ni `ofReduceBool`. Las únicas extensiones son los `elab` que leen JSON en tiempo de elaboración (ver §2.3).

### 2.3. Correspondencia formal con la prosa (cierra R-04, R-10 y R-11) [COMPILADO, MIO]

- **Tipos.** `#check` confirma los enunciados citados en §10 y S6. Destacan:
  - `reflejado_sonido` (supone `0<a`, `1<J`, `J≤a+1` y concluye `a&&&b=0 ∧ ∃k, J=2^k`, sin paridad);
  - `reflejado_completo` (supone además `2≤a` y `b%2=0`);
  - `positividad` (supone hojas positivas, constantes 1, 2, 3, 4, `4≤v 49`, `GatesO` y `Comp`, nunca la positividad de las puertas);
  - `teoremaPublicoAM`.
- **Definiciones**, comprobadas por `rfl` o `simp` en mi control:
  - `coef117 a v` $=F(F-2)$ con $F=(a-1)(a^2-1)v^2$, es decir $B(B-2)$ de E19;
  - `moduloD t P` $=((t+P)^2-1)-(t-P)^2$, es decir $F$ de E26–E27;
  - `dag i = .cte 0` para $i\ge159$;
  - `recuento dag 7 0 = (21,9,39)` y `recuento dag 7 128 = (7,7,17)`: valores calculados aparte desde el JSON, cuya suma da (28, 16, 56). Esto muestra que `recuento … 8 0` recorre los índices 0–255 y cuenta cada puerta 59–158 una vez;
  - `Positivo = {n // 0<n}`;
  - `asigna` coloca $e$, $p$ y los testigos donde dice la prosa.
- **Lecturas de JSON.** `Fisico100` lee `H100-2.3/via-b/combinado-100.json`; la copia que lee tiene la huella `8e4e…4845` publicada. `AMLiteral` y `AMVerificadorV1` leen `agentes/B/MOSAICO-100-AM.json` (`e42a…`) y `agentes/E/MOSAICO-100-AM-v1.json` (`65bf…`), y ambos coinciden con las huellas publicadas. La tabla de fichas entra como insumo con huella `f7dd…` (y la de 1.287 fichas, `e909…`).
- **Copias reducidas.** Comparé los enunciados de las 23 copias reducidas con sus fuentes históricos (`H100-2.x`), normalizando espacios y cortando en `:=`. **Todas las declaraciones `def` coinciden textualmente, y todos los enunciados `theorem` aparecen igual en el fuente histórico** [MIO]. Las pruebas difieren en varios casos.
  - **Límite del método:** el corte en `:=` trunca enunciados que contienen `let x := …`, como el de `Entrada104.carga`. Para esos casos sólo comparé el prefijo.
- **`PrefijoHorner`.** El `diff` frente a `H100-1.2` muestra un único cambio: el `grind` final de `horner_disj` se sustituye por dos implicaciones explícitas (`constructor` y dos `rintro`). El enunciado no cambia. El fallo de `grind` en 4.36 está preservado en `PrefijoHorner-fallo436.log`.
- **Regresión (501196, 4194305).** `ContraEjemplo23.espurio : ¬ Emite 501196 4194305` compila dentro de los 207. Es un hecho semántico. La exclusión «en el circuito final» se obtiene al combinarlo con `H23.Terminal.emision`; ningún teorema la enuncia directamente.

### 2.4. Composición AM-v1 ↔ emisión (cierra R-03) [COMPILADO, MIO]

Escribí `ComposicionV1Claude.lean` (fuera de la extracción; 159 lemas por índice y cuatro lemas de listas). Define la asignación de hojas v1 así:
- $e$ y $p$ en las hojas 0–1;
- `w : Fin 145 → Positivo` en las hojas 2–146;
- en las hojas 147–158, las constantes leídas por un `elab` propio del campo `constantes` de `MOSAICO-100-AM-v1.json`.

Con ella demuestra:

```
theorem certificado_v1 :
  (∀ e p, 0<e → 0<p → (Emite e p ↔ ∃ w : Fin 145 → Positivo, H100AMV1E.verificador (sigma e p w))) ∧
  constV1 = constantesAM ∧ puertas.length = 100 ∧ (puertas.filter suma).length = 44 ∧ paresV1.length = 128
```

Axiomas: los tres estándar. Esto prueba formalmente que el verificador AM-v1 de 100 puertas (44 sumas y 56 productos sobre hojas), con sus 128 comparaciones, decide la emisión. También prueba que las constantes del JSON v1 son las del DAG original.

---

## 3. ROM: casos separados por resultado [MIO]

**Método:**
- Simulador en C de las 226 filas de S4, con enteros de 128 bits; marca desbordamiento al superar $2^{120}$.
- Referencia: semántica v1 reimplementada en Python con detección de ciclos.
- Presupuesto: $3\cdot10^9$ pasos ($3\cdot10^8$ para no-emisores con ciclo en la batería positiva; $3\cdot10^{10}$ para errores tardíos y prólogo positivo).
- Los grupos A1 empiezan en el PC 0 con R0 = e y R1 = p; los grupos A2 empiezan en el PC 213 con R0 = d.

| Grupo | Referencia | Aceptados | Rechazados | Inconclusos (presupuesto) | Desbordados | Total |
|---|---|---|---|---|---|---|
| A1, batería positiva (los 183 programas válidos $<2^{23}$ que emiten algún $p\le4$) | emite | 590 | 0 | 0 | 0 | 590 |
| A1, batería positiva | no emite (se detiene) | 0 | 16 | 0 | 0 | 16 |
| A1, batería positiva | no emite (ciclo) | 0 | 0 | 26 | 0 | 26 |
| A1, muestra general (90 programas con OUT) | emite | 1 | 0 | 0 | 0 | 1 |
| A1, muestra general | no emite (se detiene) | 0 | 120 | 0 | 0 | 120 |
| A1, muestra general | no emite (ciclo) | 0 | 0 | 128 | 0 | 128 |
| A1, muestra general | referencia inconclusa (5.000 pasos) | 0 | 0 | 21 | 0 | 21 |
| A1, códigos inválidos aleatorios | no emite | 0 | 172 | 0 | 0 | 172 |
| A1, error tardío o bit sobrante | no emite | 0 | 3 | 0 | 0 | 3 |
| A1, desborde provocado (`INC 1 0` sin fin) | no emite | 0 | 0 | 1 | 0 | 1 |
| A2, prólogo (e < 60 y 3812; p ≤ 3) | no emite (inválido) | 0 | 171 | 0 | 0 | 171 |
| A2, prólogo | no emite (se detiene) | 0 | 9 | 0 | 0 | 9 |
| A2, prólogo positivo (29880; p = 1, 2, 3) | emite | 3 | 0 | 0 | 0 | 3 |
| **Total** | | **594** | **491** | **176** | **0** | **1.261** |

**Lectura de la tabla:**
- No hubo ninguna aceptación sin emisión en la referencia, ni ningún rechazo o inconcluso con emisión conocida.
- Todos los inconclusos corresponden a programas que en la referencia ciclan sin emitir (154), que no se decidieron en 5.000 pasos (21) o al desborde provocado (1). Que la ROM no termine es lo esperado para no-emisores que no se detienen.
- **Desbordados: cero.** El intento de provocarlo terminó por presupuesto: cada incremento de un registro público cuesta pasos exponenciales en la codificación $2^v(2s+1)$, así que $2^{120}$ es inalcanzable dentro del presupuesto. Por eso el simulador de 128 bits no limita estas pruebas, pero tampoco puede ejercitar valores grandes.
- **Alcance:** códigos pequeños ($<2^{26}$), sólo 11 programas positivos con DEC y $p\le4$. No es una prueba de A1/A2. Con la compilación de §2, la corrección de la ROM queda cubierta por el teorema 1.

---

## 4. Las doce incidencias

Tipos: **[M]** error matemático demostrado · **[X]** salto expositivo completable · **[F]** desacople entre tipo formal y prosa · **[C]** diferencia del modelo de coste · **[R]** problema de reproducción · **[E]** preferencia editorial.

**Resumen:** ninguna es de tipo [M]. Tras la fase 2 quedan **abiertas** R-01, R-02, R-05, R-06, R-07, R-08 y R-09, y la parte editorial de R-10. R-03, R-04, R-11 y R-12 se cierran o se reducen.

### R-01 [C] Constantes enormes gratuitas frente a la medida de Jones — **abierta, severidad alta** para el resumen y §11; nula para los teoremas 1–2
- **Localización:** resumen («cubre el alcance…»); §11, párr. 2 («comparabilidad sustancial»); §5.1.
- **Evidencia:** $\Theta$ tiene 170.149 bits; $C_0$, $C_S$ y $K_t$, 141.777; $K_o$, 141.790; $C_E$, 85.015; $K$, 28.337. $C_0$, $C_E$ y $C_S$ codifican la tabla de fichas, es decir, el intérprete universal. Jones 1982 (Teorema 3, p. 552) usa coeficientes pequeños, aunque su definición de *o* (p. 553) no los menciona. Cota verificable: sin testigos auxiliares y con constantes $\le2$, $k$ operaciones dan valores $\le2^{2^k}$, así que construir sólo $\Theta$ exige $k\ge18$.
- **Corrección mínima:** acotar al modelo «enteros fijos de cualquier tamaño como hojas gratuitas» y declarar que no se establece una cota comparable cobrando las constantes.

### R-02 [C] El teorema 1 depende de reutilizar resultados entre igualdades — **abierta, severidad media**
- **Evidencia:** Jones 1978 (p. 338) mide las operaciones «necessary to write the system». El sistema original necesita 232 operaciones sin reutilización y 191 con reutilización sólo dentro de cada igualdad; 33 puertas sirven a varias igualdades. El teorema 2 alcanza 100 bajo la lectura de 1978, a costa de 100 incógnitas.
- **Corrección mínima:** una frase en §11 que distinga qué teorema corresponde a qué medida.

### R-03 [F] Composición formal de AM-v1 con la emisión — **cerrada por el revisor**; severidad residual baja
- **Situación previa:** `H100AMV1E.equivalencia` vale para toda σ y no fija constantes ni positividad; no había un terminal AM-v1 ↔ `Emite`.
- **Fase 2:** `RevisorClaude.certificado_v1` (§2.4) compila con los tres axiomas.
- **Corrección propuesta:** incorporar este terminal, u otro equivalente, a la distribución y citarlo en §10 y en la fila AM-v1 de S6, en lugar de «su alcance local se compone».

### R-04 [R] Núcleo formal y definiciones no visibles en el paquete de lectura — **resuelta**
- Con la distribución completa compilé el núcleo (§2.1) y comprobé las definiciones que fijan el sentido de los terminales (§2.3): `todos`, `recuento`, `coef117`, `moduloD`, `dag`, `asigna` y `Positivo`.
- Queda una recomendación editorial: incluir en el paquete de lectura esas definiciones o un extracto con ellas.

### R-05 [X] Compilador general del corolario 7 — **abierta, severidad media** para el corolario 7
- El traductor de S5 cubre una cinta; S3 trabaja con varias.
- En Lean no hay ningún teorema que lleve una `Presentacion` a un programa `pg` con `Dem t p ↔ publicaP pg r p`.
- Los tramos que sí compilan son `certificadoDeduccion` (`Dem ↔ ∃ ls, p ∈ ejecuta t ls []`, una reenumeración interna) y `teoremaPublicoAM`. El hueco está entre ambos.
- **Corrección:** declarar la reducción de varias cintas a una, o restringir la afirmación sobre el traductor ejecutable.

### R-06 [F] Código 0 en presentaciones sobre `Nat` — **abierta, severidad baja**
- `Dem t p` admite `p = 0`, mientras `teoremaPublicoAM` exige `0<p`.
- **Corrección:** al formalizar el puente, exigir conclusiones positivas o desplazar los códigos.

### R-07 [E] Con $P$ impar, E12–E28 no tiene solución positiva — **abierta (mejora opcional), severidad baja**
- Desde la lectura de S2: con $b$ impar y $a\ge2$ se tiene $0<\varepsilon<\tfrac12$, y la ventana para $o$ no contiene enteros. Lo comprobé en 448 de 448 casos.
- **Corrección:** cambiar «podría» por la caracterización completa: E12–E28 son resolubles si y sólo si $J$ es potencia de dos, $(L-1)\mathbin{\&}P=0$ y $P$ es par.

### R-08 [X/E] Orden de exposición y colisiones de notación — **abierta, severidad baja**
- §5.3 usa $2c<W$ antes de establecerlo en §7.1.
- Colisiones de símbolos: $q$, $t$, $B$, $H$, $c$, $d$, $n$ y $m$.
- **Corrección:** una tabla de notación.

### R-09 [X] «Requiere exactamente» y lo que el corolario no cobra — **abierta, severidad baja**
- **Corrección:** decir «utiliza» en lugar de «requiere». Mencionar en el corolario 7 las 128 comparaciones (28 en el teorema 1), las 147 comprobaciones de dominio y que el tamaño en bits no está acotado.

### R-10 [R] Lecturas de JSON en elaboración y número de copias — **resuelta en lo técnico**; editorial pendiente
- Las huellas de los JSON leídos coinciden con las publicadas (§2.3).
- Pendiente: S6 dice «nueve copias» de `certificados/` y el paquete de lectura trae once.

### R-11 [R] Afirmaciones de §10 no verificables con el paquete de lectura — **resuelta**
- Comprobé: axiomas (§2.2), `PrefijoHorner` (§2.3), enunciados de las 23 copias (§2.3) y regresión (501196, 4194305) (§2.3).
- **Matiz:** la exclusión «en el circuito final» es un corolario de `espurio` más `emision`, no un teorema propio. Conviene decirlo así en §10.

### R-12 [R/X] Regeneración independiente de la tabla de fichas — **reducida a severidad baja (documental)**
- La tabla es un insumo con huella fija, y la corrección de su uso queda implicada por el teorema 1 compilado.
- No regeneré las 1.287 fichas desde las reglas de A3, así que la descripción en prosa de A3 sigue sin contraste independiente.

---

## 5. Observaciones nuevas de la fase 2 (fuera de la numeración)

- **O-1 [R] Requisitos de memoria.** `Circuito` necesita bastante más de 6 GiB (unos 15 GB de memoria de trabajo en Linux). Con 8 GB de RAM y sin swap, la receta falla incluso con `--trabajos 1`, y el valor por defecto `--trabajos 4` es todavía más exigente. **Corrección:** declarar en `README.md` y en el procedimiento la memoria mínima y el tiempo esperado.
- **O-2 [R] Portabilidad.** La receta funcionó en Linux sin cambios, pero 9 de 207 objetos no son idénticos byte a byte a los de Windows. No afecta la validez; conviene declararlo.
- **O-3 (autocorrección).** El «249/249» de mi fase 1 incluía un solo caso positivo. Queda sustituido por la tabla de §3.

---

## 6. Conclusiones

### 6.1. Se sostienen
- **Teoremas 1 y 2** como enunciados Lean compilados en frío, con tres axiomas estándar, cuyos tipos coinciden con la prosa. Esto incluye la normalización AM y la composición con el verificador AM-v1 (§2.4).
- **Prueba escrita** de los lemas 4, 5 y 6 y de §§5.3 y 7, sin errores detectados en la fase 1.
- **Coherencia literal** de artefactos, apéndices y JSON leídos por Lean.
- **Tramos formales del corolario 7:** proyección del canal público, `certificadoDeduccion` y `teoremaPublicoAM`.

### 6.2. Requieren trabajo
- R-01 y R-02 (comparación con Jones).
- R-05 y R-06 (tramo general del corolario 7).
- R-07 a R-10, de carácter editorial.
- O-1 (memoria).

---

## 7. Dictamen final delimitado

- **Teoremas 1 y 2: aceptables como resultados demostrados.** Los demostró Lean 4.36.0 en una réplica fría independiente (Linux, biblioteca vacía, 207 + 10 módulos, más dos controles míos), con `propext`, `Classical.choice` y `Quot.sound` como únicos axiomas. La prueba escrita, revisada aparte, no presenta errores que yo haya detectado.
  - Lo que verifica el kernel son los enunciados Lean, no la prosa. La correspondencia entre ambos la comprobé por lectura de tipos y definiciones (§2.3).
  - No reclamo identidad con la cadena histórica 4.35.
- **Corolario 7: correcto como resultado de computabilidad clásica**, con un tramo de compilación general esbozado y no mecanizado (R-05).
- **Comparación con Jones y frase del resumen: requieren acotación** (R-01, R-02). No evalúo la prioridad histórica ni la novedad.

---

## 8. Tres comprobaciones prioritarias para la ronda siguiente

1. **Tramo general del corolario 7 (R-05, R-06).** Formalizar, o al menos probar con ejecuciones, `compilar_cinta.py` sobre transductores no triviales, con la semántica de `H11.Fuente`. Documentar la reducción de varias cintas a una. Idealmente, un teorema Lean que, para una presentación dada como máquina de una cinta, produzca `pg` con `Dem t p ↔ publicaP pg r p`.
2. **Modelo de coste (R-01, R-02).** Fijar por escrito el modelo que se compara con Jones. Si se quiere una comparación fuerte, dar una cota (aunque sea superior) del número de operaciones cuando las constantes deben construirse o certificarse por puertas y testigos.
3. **Reproducibilidad (O-1, R-12, R-03).** Publicar los requisitos de memoria, integrar el terminal AM-v1 de §2.4 y regenerar la tabla de 1.287 fichas desde las reglas de A3 con un programa independiente de `COMPROBAR_TABLA.py`, cotejándola con `e909…` y `f7dd…`.

---

### Anexo: archivos entregados
- `fase2/COMANDOS.md`: comandos exactos y resultados resumidos.
- `fase2/lean-replica/`: `ACTA.json` (207 registros con fuente, objeto, comando y tiempo), `CONTROL.json`, `COMPILACION-ADICIONALES.json`, logs de los 207 + 10 módulos y logs de los tres intentos.
- `fase2/control-claude/`: `ControlRevisorClaude.lean` y su log, `ComposicionV1Claude.lean` y el comparador de copias reducidas.
- `fase2/control-claude/composicion-v1/`: `REGISTRO-COMPOSICION-V1.md` (comando, versión y huella de Lean, `LEAN_PATH`, huellas de fuente, objeto y JSON leídos, código de salida 0, axiomas de `emision_v1` y `certificado_v1`), la salida íntegra de Lean y el objeto. Una segunda compilación independiente del 27 nov 2026 reprodujo el mismo objeto byte a byte (SHA-256 `93022762…3ed8`).
- `REVISION-CLAUDE-MOSAICO-100-v0.2.md`: este informe, también dentro del ZIP.
- `fase2/rom/`: `verif10.py`, `verif11.py` y los 1.261 casos en JSON (`ROM-TODOS.json`).
- Fase 1: `scripts/` y `LOG-COMPROBACIONES.txt`, sin cambios.
