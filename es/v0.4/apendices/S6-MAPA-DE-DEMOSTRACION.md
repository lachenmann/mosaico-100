# S6. Hipótesis y correspondencia entre el texto y Lean

Esta tabla es un mapa de lectura de fuentes, no un nuevo certificado de compilación. Los tipos se han cotejado en las fuentes de la distribución sellada H100-3. Las once copias originales de `certificados/` y el suplemento externo `ComposicionV1Claude.lean`, aportado por Claude fuera del sello H100-3, facilitan leer los terminales, pero las dependencias completas permanecen en el ZIP científico.

## 1. Secuencia de composición

| Paso del manuscrito | Hipótesis que deben estar disponibles | Declaración localizada y alcance |
|---|---|---|
| Semántica pública, §2 | Código válido al decodificar; alcanzabilidad desde el banco nulo; evento OUT con valor positivo. | `H11.Fuente.Emite`, en `Fuente.lean`. No depende del circuito. |
| De emisión a filas, lema 3 | $e,p>0$ y emisión real. | `H23.Semilla.completoGlobal`, `H100-2.3/via-a/Emision23.lean`: produce $w,N,j$, `Raster0`, $w<N$, dato binario y cota con bit alto libre. |
| De filas a los testigos exteriores, §7.2 | El raster anterior, $w<N$, dato exacto y cota $d<2^{w-1}$. | `H23.Mosaico.aModelo`, `H100-2.3/via-a/CompletaSem23.lean`. La dirección constructiva no parte sólo de una lista arbitraria de fichas. |
| Lectura de un modelo, §§5 y 7.1 | `Modelo e p x`, que contiene positividad y las ecuaciones físicas interpretadas. | `H23.Mosaico.deModelo`, `H100-2.3/direccion/LecturaSem23.lean`: produce un raster y la igualdad exacta con la entrada. |
| Del raster a emisión, lema 3 | Raster de la tabla fija, dato y $e,p>0$. | `H23.Semilla.sonidoSemilla`, `H100-2.3/via-a/Emision23.lean`. No añade $w\mid N$. |
| Sistema de Pell, lectura, lema 5 | $a>0$, $1<J\le a+1$, coordenadas positivas y `Literal102 a b J`. | `H23.Puerto.reflejado_sonido`, `H100-2.3/via-b/Puerto102.lean`: disjunción de $a,b$ y $J$ potencia de dos; no supone $b$ par. |
| Sistema de Pell, construcción, lema 5 | $a\ge2$, $b$ par, $1<J\le a+1$, disjunción y $J$ potencia de dos. | `H23.Puerto.reflejado_completo`, mismo archivo. La diferencia de dominios es la razón de explicitar $L\ge3$ en v0.2. |
| Correspondencia de las ecuaciones con el JSON | 45 coordenadas positivas y asignación de las hojas. | `H23.Fisico100.modeloFisico`, `H100-2.3/via-b/ModeloFis100.lean`. |
| Teorema 1 | Sólo $e,p>0$ además de la existencia cuantificada de testigos. | `H23.Terminal.emision` y `certificado`, en `Certificado100.lean`; este último incluye orden y recuento del mismo DAG. |
| Signos de magnitudes, lema 6 | Hojas positivas, constantes 1,2,3,4 con su valor, umbral suficiente, puertas y comparaciones originales. | `H100AM.positividad`, en `AMSignos.lean`; `AMCertificado.lean` verifica esas premisas para el circuito concreto. |
| Índice largo exacto | $a>0$, $J>0$ y `Literal102 a b J d`. | `H100AM.indice_exacto`, en `AMIndice.lean`: $z_4=Y_{a+2b+1}(z_0)$. No se confunde con el índice del punto inicial de base $m+1$. |
| Normalización algebraica | Asignación entera arbitraria de valores a los hilos; no positividad de todos los originales. | `H100AM.equivalencia_algebraica` y `comp_cambia`, en `AMAlgebra.lean`. |
| Teorema 2 | $e,p>0$; el signo de las magnitudes se demuestra dentro de la dirección constructiva. | `H100AM.equivalencia_existencial`, `misma_emision`, en `AMCertificado.lean`. |
| AM literal y coste | Importación del JSON canónico B, cotejado con la copia de distribución. | `H100AM.literal_coincide`, `mismas_constantes`, `emision_literal`, `certificadoAM`, en `AMLiteral.lean`. |
| AM-v1 | Cualquier asignación entera sobre las hojas y renumeración fija. | `H100AMV1E.equivalencia`, `cuenta`, `todas_hojas`, en `AMVerificadorV1.lean`. El terminal `RevisorClaude.certificado_v1`, en el suplemento nuevo, fija parámetros, testigos positivos y constantes leídas del JSON, y compone la equivalencia con emisión. |

## 2. Dos puntos de Pell que no deben confundirse

El primer punto tiene base $m+1$ y segunda coordenada divisible por $mJ$; su índice es un múltiplo de $m$ y puede crecer para satisfacer la guarda. Su primera coordenada se llama $t=z_0$.

El segundo tiene base $t$ y segunda coordenada $Y=z_4$. El ancla fija exactamente su índice en $m$. Para demostrar únicamente $Y>t$, `indice_signo` utiliza la propiedad más débil de que su índice es al menos dos: E15 excluye $Y_1(t)=1$. La normalización de signos no necesita reidentificar todos los puntos largos.

## 3. Extremos formales del corolario de demostrabilidad

| Obligación | Declaración / estado |
|---|---|
| Transporte de palabras y serialización de programas válidos | `H24.Puente.positiva`, `texto`, `decodificaCodigo`, en `Puente24.lean`. |
| Supresión de emisiones privadas conservando las públicas | `H24.Puente.proyecta`, mismo archivo. |
| Clausura deductiva y certificados de líneas | `H24.Puente.certificadoDeduccion`, mismo archivo, para el tipo abstracto de presentación. |
| Recuperación acotada por etapas | `H24.Puente.recuperacion`, mismo archivo. Su ejecución efectiva requiere publicadores ejecutables. |
| Canal público y AM | `H103.A.teoremaPublicoAM`, `PuenteAM.lean`. |
| AM y replay finito | `H103.A.certificadoAM_replay`, mismo archivo. |
| Traductor uniforme desde una descripción arbitraria de cálculo hasta la ejecución v1 | Prueba matemática escrita en S3–S5; no íntegramente formalizado. No se lo reemplaza por una hipótesis oculta ni se declara cerrado en v0.3. |

## 4. Qué se ha comprobado

Claude recompiló en Linux con Lean 4.36.0 los 207 módulos del núcleo y diez adicionales, y compiló sus controles y la composición AM-v1. Los registros recibidos respaldan esa reproducción independiente. La edición v0.3 contrastó hashes y recibos, pero no volvió a compilar Lean. El resultado no establece identidad binaria de toda la cadena histórica: nueve objetos difieren entre plataformas. Los párrafos ampliados de S2 siguen siendo prueba escrita salvo los alcances de kernel explícitamente enumerados.

La composición AM-v1 y sus axiomas se documentan en [el registro recibido](../material-tecnico/REGISTRO-COMPOSICION-V1.md). El [procedimiento del suplemento](../material-tecnico/REPRODUCIR-AM-V1.md) permite recompilarlo después del núcleo y de los diez módulos adicionales.
