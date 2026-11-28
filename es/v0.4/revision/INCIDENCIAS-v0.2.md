# Revisión matemática adversarial del manuscrito español v0.1 → v0.2

26 de noviembre de 2026. Se leyeron el cuerpo y S1–S5 como una cadena de argumentos. Se cotejaron las versiones actuales de la bóveda con los archivos de trabajo: el manuscrito y los cinco suplementos coincidían. Se conservaron v0.1, los artefactos físicos y todas las fuentes Lean.

## Dictamen de esta ronda

**Revisión escrita completada en los puntos examinados; v0.2 preparada para una nueva lectura matemática humana.** No se identificó un contraejemplo al teorema principal ni se cambió la relación representada. Sí se encontró una diferencia de dominio entre el lema escrito de Pell y su dirección constructiva formal, y varios pasos decisivos demasiado comprimidos para una lectura verificable. La reproducción fría del kernel no se realizó y no se declara cerrada. Tampoco es una revisión por pares ni una evaluación bibliográfica exhaustiva.

| ID | Incidencia concreta en v0.1 | Efecto y corrección v0.2 | Estado |
|---|---|---|---|
| R01 | El lema 5 no explicitaba L≥3, mientras `reflejado_completo` exige a=L−1≥2. | Se escribe el dominio común L≥3, P>0, 1<J≤L y se demuestra L>J≥R>Θ>4 antes de aplicarlo. No se afirma que el caso L=2 sea falso: se corrige el desacople con el tipo formal disponible. | Corregida en cuerpo, S1 y S2; documentada en S6. |
| R02 | El ancla P2 resumía la reducción de índices y la exclusión del signo sin desarrollar sus intervalos. | Se prueban β≥2, las dos congruencias de base, y\|j, reducción a d0≤j, cota Y_d0+y<u y unicidad de i=k. Se separa y=1. Se desarrolla la construcción ℓ=4j±k y la positividad de sus cocientes. | Desarrollada matemáticamente en S2 P2. Sin nueva compilación. |
| R03 | El cuerpo decía que B era suficientemente grande; la lectura del resto y del coeficiente dejaba implícitas las cotas intermedias. | Se deducen t≥(m+1)^m, B≥4·2^ν, A_ν≤2^ν, Y≥3B^ν/4, μ>B^n y S_n>μ. Se deduce T=B^n por unicidad del resto. | Desarrollada en S2 P3–P4. |
| R04 | La paridad de P estaba enunciada, pero su necesidad constructiva quedaba escondida en el signo de la cola. | Se define el entero truncado Q y el error ε explícitamente; se prueba ε≤0 para P par y T/2−1≤H≤T−1. Un ejemplo a=2,b=1,B=64 muestra H=T+127>T si se omite la paridad en este argumento. No es un contraejemplo al sistema completo. | Corregida y contrastada con ensayo exacto. |
| R05 | La selección binaria de §5 podía leerse antes de haberse probado que R,J eran potencias de dos. | Se explicitan las hipótesis del lema 4 y la secuencia: obtener escala sin paridad, luego paridad, luego soportes y máscara. Se exponen los intervalos binarios que separan los bloques. | Corregida en cuerpo y S1 A10. |
| R06 | El paso a un prefijo antiguo admitía N no múltiplo de w y semillas posteriores, pero K≥w aparecía demasiado condensado. | Se excluye K<w por el sur positivo de la primera fila, tanto ante una nueva semilla como en el final. Se transportan los dos bordes a los índices K−1 y K−w sin suponer w\|K. | Desarrollada en S1 A10. |
| R07 | La tabla formal enumeraba terminales, pero no las hipótesis de los enlaces ni la diferencia entre índice largo exacto y cota de signo. | S6 enlaza simulación, lectura, construcción, normalización, literales, contador y corolario; distingue a>0 de a≥2. Explica que el signo sólo necesita índice≥2. | Añadido mapa de demostración. |
| R08 | La bibliografía del borrador sólo contenía Jones; faltaba situar la contribución frente a formalizaciones previas pertinentes. | Se incorporan referencias primarias para Lean 2018, Coq 2019 e Isabelle 2025 con alcance acotado. Se evita equiparar grado/incógnitas con puertas. La búsqueda de prioridad sigue abierta. | Ampliación documental puntual, no exhaustiva. |
| R09 | S2 reutilizaba N, M y B con significados distintos de los campos del mosaico y no distinguía suficientemente las dos bases de Pell. | La exposición revisada usa ν para índice polinómico, μ para módulo y β para la base del ancla; identifica expresamente los dos índices y el hilo B del apéndice A. | Corregida en S2. Las letras literales del artefacto no se alteran. |

## Controles realizados

- Identidad de los cuatro JSON de apoyo y de las fuentes Lean respecto de v0.1.
- Conservación literal de los apéndices A–D, excepto enlaces al nuevo nombre de archivo.
- Cien identidades residuales y tabla AM, 28 ecuaciones originales y cien puertas impresas.
- Hipótesis y nombres de los teoremas relevantes cotejados en las fuentes.
- 132 ensayos exactos de expansión, resto, cociente, paridad y márgenes; 66 cubren la construcción con b par.
- 32 verificaciones de las congruencias del ancla construida, sin materializar sus coordenadas finales gigantes.
- Control negativo de paridad descrito en R04.
- Enlaces locales y manifiesto de la entrega.

Los ensayos son evidencia finita de las fórmulas ampliadas, no una demostración de universalidad ni la construcción de soluciones completas de MOSAICO. La prueba general se expone en S2; los términos del certificado no se han vuelto a elaborar en esta revisión.

## Obligaciones que continúan abiertas

| ID | Obligación | Alcance |
|---|---|---|
| A01 | Reproducción fría independiente de 207+10 módulos en Lean 4.36.0. | Pendiente; el entorno de revisión no dispone del compilador. Se proporciona la receta de la distribución original. |
| A02 | Integración completa del traductor general de teorías en el kernel. | Permanece como límite formal conocido; no es un error corregido por cambiar la prosa. |
| A03 | Prioridad específica de arquitectura/certificación y corpus histórico incompleto. | La consulta puntual de tres trabajos no cierra esta investigación. |
| A04 | Lectura matemática humana y revisión por pares. | v0.2 facilita esa lectura; no la sustituye. |
| A05 | Autoría, afiliación, contribuciones, licencia y destino editorial. | Deben fijarse antes de enviar; no se inventan en el manuscrito. |

La edición española sigue siendo el maestro. No se inicia traducción inglesa con esta entrega.
