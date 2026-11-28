---
title: "MOSAICO-100 — Cotejo bilingüe de la traducción inglesa v0.2"
language: es
date: 2026-11-28
status: cotejo-del-coordinador-completado-revision-independiente-pendiente
---

# Cotejo bilingüe del manuscrito y los seis suplementos

Se tradujeron íntegramente S1–S6 desde la edición española v0.4 y se incorporaron a una nueva edición inglesa v0.2. El manuscrito inglés conserva el contenido de v0.1; cambian la fecha y versión de traducción y los enlaces a los suplementos, que ahora apuntan a las versiones inglesas locales. Se conservan el español congelado y el inglés v0.1.

Este cotejo lo realizó el mismo coordinador que preparó la traducción. No constituye un dictamen independiente ni otra reproducción de Lean. La lectura compara el alcance de los textos y sus interfaces; no sustituye las auditorías matemáticas o de kernel anteriores.

## Puntos críticos cotejados

| Punto | Correspondencia conservada |
|---|---|
| Emisión pública | `Emite` sigue siendo un evento OUT alcanzable; no basta una coincidencia del contenido de un registro. Se retiene el rechazo de códigos inválidos completos. |
| Cuantificación común | Las igualdades se satisfacen simultáneamente por una sola asignación positiva; no se permite un vector distinto por fila. |
| Coste | Se mantienen constantes fijas gratuitas de tamaño arbitrario, comparaciones y dominio declarados aparte, y las diferencias entre DAG y AM. |
| Fronteras | S1 conserva la posibilidad de una última fila incompleta y no supone que el ancho divida el número de sitios. La prueba del primer corte usa sus dos bordes. |
| Transporte | Se conserva el residuo que determina la entrada desde el selector, además de la suma de complementos. |
| Dominios Pell | S2 distingue la lectura formal con a>0 y la construcción con a≥2; la caracterización escrita usa el dominio común. |
| Paridad | La escala se obtiene sin suponer b par. La exclusión de b impar en el dominio común sigue atribuida a la prueba escrita; no se inventa otro terminal Lean. |
| Índices | El primer punto en base m+1 tiene índice múltiplo de m; sólo el segundo punto, en base t, queda fijado exactamente en m. |
| Ancla y márgenes | Se conservan los cocientes positivos, la igualdad exacta de discriminantes, la unicidad del resto y las desigualdades estrictas de redondeo. |
| Demostrabilidad | S3 exige descripciones efectivas, conserva la reconsideración de reglas anteriores, los canales privados/públicos y la recuperación finita. No identifica funciones abstractas con algoritmos ejecutables. |
| Cintas | S3 contiene el argumento general multicinta; S5 implementa una cinta. La traducción no identifica ambos compiladores ni los declara formalizados por completo. |
| Procedencia | S6 mantiene el suplemento de Claude fuera del sello H100-3; el relato histórico de compilación no se amplía silenciosamente con la réplica Windows posterior. |

No se detectó en este cotejo una alteración de estas hipótesis o conclusiones. Esto no equivale a una nueva demostración de los resultados ni elimina la conveniencia de una lectura crítica independiente del inglés.

## Comprobaciones reproducibles

El archivo TRANSLATION-CHECKS.json y check_translation.py documentan:

- Siete textos cotejados: cuerpo y seis suplementos.
- 1.505 expresiones matemáticas conservadas con sus multiplicidades: 634 del cuerpo y 871 de los suplementos.
- Fórmulas destacadas conservadas en orden tras normalizar espacios y traducir las palabras otherwise/odd/even dentro de comandos de texto.
- 28 filas de ecuaciones originales, 100 puertas y 100 relaciones AM conservadas; sólo se traduce la etiqueta de dependencia «Sólo hojas».
- Las 226 filas literales de la ROM y el bloque de comando de S5 conservados exactamente.
- Referencias de código y huellas conservadas. Diez enlaces ingleses internos comprobados; ocho dependencias de la edición española registradas por separado.

La conservación automática de fórmulas no demuestra fidelidad semántica de toda la prosa. No se ejecutó Lean durante este trabajo ni se modificaron JSON o fuentes formales.

## Decisiones de traducción y pendientes

Se conserva el nombre formal `Emite` y se traduce su significado como output. En soportes binarios, «disjunción» se traduce como disjointness. En S3, el registro de fórmulas justificadas se traduce como record para distinguirlo de los registros de máquina. Las etiquetas de instrucciones de S4 y el nombre pila dentro de una fórmula de S5 permanecen literales, acompañados de explicación inglesa.

La firma autorizada es A. Peña; afiliación inglesa: Independent researcher. Quedan revisión independiente del inglés y decisiones de correo, contribuciones, licencias, depósito y destino. La futura edición de envío deberá incorporar de manera explícita la réplica Windows en ambos idiomas. No se ha realizado depósito ni envío.
