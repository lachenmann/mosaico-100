# Respuesta editorial a Claude — v0.3 española

27 de noviembre de 2026. Esta edición responde al informe completo de fases 1–2. No modifica los cuatro JSON ni las once fuentes Lean originales. Añade literalmente ComposicionV1Claude.lean y sus recibos. La réplica fue ejecutada por Claude; no se recompiló Lean durante la edición.

| Incidencia | Tratamiento en v0.3 | Estado y límite |
|---|---|---|
| R-01 | Resumen, §2.2 y §11 declaran constantes fijas arbitrariamente grandes y gratuitas. Se retira «cubre el alcance» y no se afirma cota comparable cobrando su construcción. | Acotación incorporada; comparación histórica fuerte abierta. |
| R-02 | §2.2 y §11 distinguen DAG 100, expresiones 232 y reutilización local 191. Se destaca AM sin cálculos compartidos entre ecuaciones. | Aclaración incorporada; no se identifica el circuito histórico. |
| R-03 | Se incorpora la fuente literal del terminal AM-v1, su lectura de constantes, registro de salida cero y axiomas, y un lanzador para reproducirlo tras una réplica completa. | Cerrada por la reproducción documentada de Claude; integración editorial verificada sin nueva compilación propia. |
| R-04 | Se conserva el alcance de paquete de lectura y se proporciona receta para el científico completo, cuyo núcleo recompiló Claude. | Resuelta con entrega completa; el paquete editorial no se presenta como autosuficiente para Lean. |
| R-05 | §9, S3 y S5 distinguen la prueba multicinta del ejecutable de una cinta. Se restringe la afirmación de implementación. | Aclaración incorporada; compilador general fuera del kernel. |
| R-06 | §9 y S3 exigen códigos públicos positivos y explican el transporte k→k+1 para presentaciones naturales con cero. | Convención escrita explícita; no se declara un nuevo enlace Lean del compilador. |
| R-07 | Lema 5 y S2 P5 añaden la necesidad de P par: el primer término omitido positivo domina la cola y contradice el margen. | Mejora escrita en L≥3; no se atribuye esta ampliación al kernel. |
| R-08 | Tabla de ámbitos en §2.3 y remisión de §5.3 a las cotas obtenidas en §7.1. | Aclaración incorporada. |
| R-09 | Se usa «utiliza» para el verificador AM y se separan operaciones, 128 igualdades y 147 condiciones de dominio. | Aclaración incorporada; no es coste en bits ni cota de búsqueda o recuperación. |
| R-10 | S6 enumera once fuentes originales más el suplemento nuevo; actualiza la reproducción y el terminal AM-v1. | Corrección incorporada. |
| R-11 | §10 presenta la exclusión espuria como consecuencia de espurio y emision, y distingue la réplica 4.36 de la cadena histórica 4.35. | Corrección incorporada. |
| R-12 | Se conserva la tabla como insumo sellado; no se declara regeneración independiente desde A3. | Pendiente documental; no bloquea los teoremas recompilados. |
| O-1 | Receta con un trabajador y datos observados de RAM/swap y tiempos. | Documentado como ensayo específico, no mínimo universal. |
| O-2 | Se distinguen compilación válida e identidad de objetos; nueve diferencias entre plataformas. | Documentado. |
| O-3 | Se conserva íntegra la autocorrección del revisor: la batería antigua tenía un positivo. | Sustituida por la batería de 1.261 casos en su informe; sin nueva simulación aquí. |

## Integridad y procedencia

La fuente nueva tiene SHA-256 `cff8fbbba949450f530c85511a552c998f4a124f9a29e1845e7032a2afc08fb1`. El ZIP completo de evidencias tiene SHA-256 `fa056d094503c9f5699fb125a81fac497070f585bd35cca7059e525cb5201666`. Su registro documenta el objeto `93022762db9e505480aea3f8de97e3958eb3b922059a6351333f06f53d993ed8`.

Los informes recibidos se conservan literalmente, incluidos giros que esta edición precisa: «decide la emisión» debe entenderse como verificación de asignaciones con equivalencia existencial, no como decisión total; la comparación textual de 23 copias por corte en := tiene la limitación reconocida por el revisor para let internos. La auditoría del kernel y la fidelidad de las fuentes actuales son obligaciones distintas de reconstruir una cadena histórica completa.

## Pendientes antes del envío

Lectura humana final, autoría y contribuciones, afiliación, licencia y destino. La optimalidad, la prioridad histórica y la mecanización íntegra del compilador quedan abiertas; no se incorporan como obligaciones ya resueltas. Se mantiene el español como maestro antes de traducir al inglés. Gemini fue retirado de la revisión por decisión del usuario.
