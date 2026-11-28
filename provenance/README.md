# Procedencia de la importación

Este repositorio distingue tres distribuciones originales:

| Distribución | SHA-256 |
|---|---|
| H100-3-REPRODUCIBLE.zip | `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba` |
| MOSAICO-100-MANUSCRITO-v0.4-PAQUETE.zip | `993d4971f806b8e2a36ac8e0ccdb0f9a3065c09bc4dd0e2941916d1a15e69265` |
| MOSAICO-100-EN-v0.2-LECTURA.zip | `50a87a1382a1cedce33919b6904a02cbb3bb669482336e64d62b0a62ea7841ea` |

Las tres huellas se comprobaron antes de extraer. IMPORTED-FILES.json identifica para cada uno de los 372 archivos importados su ruta en el repositorio, ruta en la distribución original, tamaño y SHA-256. No se normalizan terminadores de línea ni se reescriben las fuentes o los manifiestos originales.

- es/v0.4/ conserva los 55 archivos del paquete editorial español.
- en/v0.2/ conserva los 12 archivos de la traducción y su cotejo.
- scientific/ conserva un subconjunto de 305 archivos de H100-3: el plan sellado del núcleo, sus 207 fuentes, 82 insumos, el control y la receta fría, los diez módulos adicionales, la receta adicional y sus JSON AM. El original completo incluye más historia y objetos que no se incorporan a Git.

Los scripts nuevos de tools/ y la documentación raíz explican esta integración; no pertenecen al sello histórico H100-3. El suplemento de Claude permanece como fuente externa en es/v0.4/certificados/, con su procedencia y espacio de nombres original. Dejar de usar Claude en revisiones futuras no altera su contribución histórica.

El acta Windows y la ficha editorial son notas posteriores al sello español. Se conservan separadas. La futura edición de envío deberá incorporar esos cambios de manera explícita en ambos idiomas.

No se ha asignado una licencia general al repositorio. Las condiciones de texto, código, datos y material de terceros deben fijarse antes de una publicación pública. Las copias históricas contenidas en informes de revisión se preservan con su atribución; no se incorporan PDF bibliográficos históricos a esta selección científica.
