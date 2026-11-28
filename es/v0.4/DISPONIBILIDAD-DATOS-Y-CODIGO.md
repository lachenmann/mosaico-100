# Disponibilidad de datos y código — v0.4

## Distribución científica base

H100-3-REPRODUCIBLE.zip, SHA-256 `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba`, contiene la biblioteca completa para Lean 4.36.0 y la receta H100-3-EMPAQUETADO/REPRODUCIR-PAQUETE.py. Se requiere una extracción nueva. El paquete editorial no incluye todas sus dependencias. No se inventa un DOI ni una URL pública de depósito: el repositorio permanente y la licencia deben fijarse antes del envío.

## Datos del manuscrito

Los cuatro JSON literales están en artefactos/ y sus hashes individuales en SHA256SUMS.txt y PROCEDENCIA-EDITORIAL.json. Sus dimensiones y tablas son verificables con `python verificar_manuscrito.py`, ejecutado sobre la carpeta editorial completa. Los apéndices indican expresamente cuándo un comando debe ejecutarse desde la extracción científica H100-3.

## Suplemento externo AM-v1

Fuente: [ComposicionV1Claude.lean](certificados/ComposicionV1Claude.lean). Aportado y compilado por Claude (Anthropic) en el proceso de revisión; conservado literalmente, sin cambio de espacio de nombres. Está fuera de la distribución sellada H100-3 y su integración editorial no se presenta como nueva compilación propia.

SHA-256 fuente: `cff8fbbba949450f530c85511a552c998f4a124f9a29e1845e7032a2afc08fb1`.

[Registro técnico de compilación](material-tecnico/REGISTRO-COMPOSICION-V1.md) · [Salida íntegra de axiomas](material-tecnico/ComposicionV1Claude.salida.txt) · [Procedimiento](material-tecnico/REPRODUCIR-AM-V1.md).

El recibo documenta Lean 4.36.0, salida cero, los axiomas propext, Classical.choice y Quot.sound y el objeto `93022762db9e505480aea3f8de97e3958eb3b922059a6351333f06f53d993ed8`. La nueva lectura de Claude comunica además una ejecución satisfactoria del lanzador v0.3 en modo --recibo sobre su réplica existente; no ensayó allí --recompilar ni repitió el núcleo. Esa comunicación no se confunde con un ensayo propio de la versión editorial modificada.

## Alcance del material de lectura

Las fuentes seleccionadas de certificados/ permiten leer los terminales y el suplemento, pero no todas las definiciones de sus dependencias. Para comprobarlas se requiere la distribución científica base. La ampliación del paquete con extractos literales adicionales queda como mejora documental; no se declara autosuficiente ni recompilado el paquete editorial.

El lanzador técnico v0.4 añade controles de trazabilidad y axiomas. Se verificaron diez ensayos con datos sintéticos; su ejecución completa con Lean permanece sin repetir en esta edición.
