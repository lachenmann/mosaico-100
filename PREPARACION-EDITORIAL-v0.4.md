---
title: "MOSAICO-100 — Preparación editorial y traducción"
language: es
date: 2026-11-27
status: borrador-datos-de-autor-parciales
source-version: "es/v0.4"
---

# Preparación editorial de MOSAICO-100

Documento de trabajo externo al sello de la edición española v0.4. El manuscrito y los paquetes científicos conservan sus versiones y huellas. Esta ficha prepara decisiones de publicación; no constituye un envío ni una autorización para publicar.

## Datos para la portada

| Campo | Estado |
|---|---|
| Título español | Un verificador diofántico universal de cien operaciones aritméticas mediante mosaicos |
| Nombre de autor para publicación | A. Peña |
| Afiliación | Investigador independiente |
| Correo público de correspondencia | Pendiente de confirmación |
| ORCID | No aportado; se incorporará sólo si existe y se indica |
| Versión española de referencia | v0.4, 27 de noviembre de 2026 |
| Licencia del texto | Pendiente |
| Licencia del código y datos | Pendiente; revisar procedencia y condiciones de componentes de terceros |
| Depósito público y enlace permanente | Pendientes |
| Destino de publicación | Pendiente |

## Declaración propuesta sobre asistencia de IA

Texto para revisión del responsable del proyecto antes de incorporarlo al manuscrito:

> Este trabajo se desarrolló con asistencia de herramientas de inteligencia artificial para explorar construcciones, redactar y revisar argumentos, producir código y organizar verificaciones. Se utilizaron ChatGPT/Codex (OpenAI) y Claude (Anthropic). Claude realizó una revisión separada del manuscrito y una reproducción fría en Linux con Lean 4.36.0; durante esa revisión aportó el suplemento `ComposicionV1Claude.lean`, que se conserva con su procedencia y fuera del sello científico H100-3. El responsable del proyecto ejecutó además una recompilación fría local en Windows con Lean 4.36.0. Las declaraciones formales y sus dependencias fueron comprobadas por Lean en los entornos documentados. Las herramientas de IA no se presentan como autores humanos ni sus informes como arbitraje editorial externo. La responsabilidad por el contenido y las afirmaciones de la versión publicada corresponde a sus autores humanos.

La atribución detallada de contribuciones humanas queda pendiente de confirmación: no se deduce quién concibió, demostró o implementó cada componente a partir de la sola coordinación del proyecto. Los modelos concretos, fechas y tareas se añadirán cuando consten en los registros; no se inventan versiones.

## Nota propuesta de reproducibilidad

> La distribución científica H100-3 y el suplemento editorial AM-v1 disponen de procedimientos y registros de compilación con Lean 4.36.0. La revisión de Claude documenta una réplica fría Linux. La transcripción aportada por el responsable del proyecto documenta otra réplica fría en Windows: 207 módulos del núcleo, diez adicionales y el suplemento AM-v1 terminaron con salida cero. Los terminales `RevisorClaude.emision_v1` y `RevisorClaude.certificado_v1` declaran únicamente `propext`, `Classical.choice` y `Quot.sound`. El objeto del suplemento tiene la misma huella SHA-256 en ambas réplicas. Esta coincidencia no se extiende como afirmación a todos los objetos de la biblioteca.

[Acta de la réplica Windows](ACTA-REPLICA-WINDOWS-v0.4.md). El acta de coordinación recoge la transcripción recibida; no declara una ejecución propia del coordinador ni una inspección directa de los archivos del PC.

La sección sellada de disponibilidad de v0.4 conserva el estado anterior a esta réplica. Al preparar la edición de envío habrá que actualizarla con esta evidencia y el depósito permanente, preservando v0.4 como referencia histórica.

## Afirmaciones que deben conservarse en traducción y envío

- Relación representada: `Emite(e,p)` para la numeración explícita de la máquina pública y parámetros positivos.
- Original: 45 testigos positivos, 28 igualdades, 28 sumas, 16 restas y 56 productos, con reutilización de resultados.
- AM: 145 testigos positivos, 128 igualdades, 44 sumas y 56 productos, sin reutilizar resultados calculados entre ecuaciones.
- Constantes enteras fijas de tamaño arbitrario como hojas gratuitas; comparaciones y dominio fuera del presupuesto aritmético declarado.
- Las cotas son superiores en los modelos definidos: no expresan optimalidad, coste de búsqueda ni complejidad de bits.
- El compilador general de teorías conserva una justificación escrita fuera del kernel. La regeneración independiente de fichas y la prioridad histórica específica mantienen su alcance abierto.
- El certificado AM-v1 aportado durante la revisión permanece distinguido de la distribución científica sellada H100-3.

## Base terminológica para el inglés

| Español | Inglés propuesto |
|---|---|
| verificador diofántico universal | universal Diophantine verifier |
| operación aritmética | arithmetic operation |
| testigo positivo | positive integer witness |
| igualdad | equality |
| emisión / emite | output / outputs |
| reutilización de resultados | reuse of computed results |
| hoja gratuita | zero-cost leaf |
| coincidencia de colores | matching colors |
| mosaico finito | finite tiling |
| ecuación de Pell | Pell equation |
| cota superior | upper bound |
| reproducción fría | clean rebuild |

Título inglés provisional: *A universal Diophantine verifier using one hundred arithmetic operations via tilings*. La traducción mantendrá el contenido matemático de la versión española y las referencias cruzadas. Cualquier corrección matemática surgida durante la traducción se registrará también en español.

## Orden de cierre

1. Nombre y afiliación confirmados: A. Peña, investigador independiente. Confirmar correo; revisar la declaración de asistencia de IA y las contribuciones humanas.
2. Fijar licencias y procedencia de los componentes, depósito y destino. Las condiciones del destino se comprobarán antes de adaptar o enviar el manuscrito.
3. Preparar una edición de envío derivada de v0.4 que incorpore los datos editoriales y la réplica Windows, con un registro de cambios y un nuevo manifiesto.
4. Traducir el manuscrito y sus suplementos; cotejar fórmulas, cuantificadores, hipótesis, recuentos, nombres de declaraciones Lean y referencias.
5. Preparar los archivos finales para revisión humana antes del depósito o envío.

No se ha realizado depósito público ni envío a una revista. La ficha no asigna una licencia ni fija un destino por defecto.