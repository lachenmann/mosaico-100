# Reproducción desde el repositorio

Requisitos: Python 3.11 o posterior, biblioteca estándar y, para recompilar, Lean 4.36.0 ya instalado. Los comandos no instalan dependencias.

## Integridad y cotejos sin Lean

Desde la raíz:

```powershell
python -X utf8 -B tools/verificar_repo.py
```

Se comprueban las huellas de los 372 archivos importados, las 207 fuentes del núcleo y sus 82 insumos. Después se ejecutan el verificador editorial español y el cotejo inglés en copias temporales. Los informes sellados permanecen intactos. Esta orden no ejecuta Lean.

## Núcleo, módulos adicionales y suplemento AM-v1

Con PowerShell:

```powershell
python -X utf8 -B tools/reproducir.py --lean "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe" --trabajos 1
```

En Linux o macOS, indique la ruta del ejecutable instalado, o use `--lean /ruta/a/lean`. Si Lean 4.36.0 está en PATH, puede omitirse --lean. El lanzador comprueba la versión antes de crear la salida y no descarga herramientas.

Se crea build/ seguido de una marca UTC. --out permite elegir otra carpeta nueva. Si existe, la orden aborta sin sobrescribirla. La receta copia las fuentes científicas a esa carpeta, restituye los insumos del snapshot a sus rutas de lectura y ejecuta:

1. La receta original `replicar_nucleo_frio.py`: compila 207 módulos, en orden de dependencias, con LEAN_PATH limitado a su biblioteca nueva. Compila también el control del núcleo y comprueba los axiomas.
2. La receta original `reproducir_adicionales.py`, fijando únicamente la ruta del ejecutable y las bibliotecas nuevas: diez módulos adicionales, sin cachés anteriores del proyecto.
3. La fuente literal `ComposicionV1Claude.lean`: compila el suplemento externo y exige la presencia de sus dos terminales y axiomas contenidos en propext, Classical.choice y Quot.sound.

Los scripts originales y sus comprobaciones de fuentes/insumos conservan sus bytes. El lanzador de integración es nuevo. Los .olean, logs y recibos se escriben bajo la salida nueva, nunca sobre la edición ni el snapshot versionados. El recibo final es RESULTADO.json.

La ejecución puede ser larga y consumir bastante memoria. La reproducción Linux anterior documentó aproximadamente 15 GB para Circuito, con un trabajador y swap. Los resultados Windows aportados por el usuario están en el acta de réplica. Las cifras dependen del entorno y no son límites garantizados.

## Qué se comprobó al crear este repositorio

Se verificaron integridad, estructura editorial y cotejo de traducción, y la sintaxis de los nuevos scripts Python. No se ejecutó aquí la receta Lean completa del nuevo lanzador de integración. Las reproducciones Lean anteriores de 207+10+suplemento siguen documentadas por separado; no se atribuyen a este nuevo script.

## Distribución histórica completa

El repositorio contiene una selección de fuentes e insumos para la receta descrita. El original H100-3-REPRODUCIBLE.zip tiene 2.175 archivos, incluidos objetos, registros y bibliografía histórica. Su SHA-256 es `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba`.

La receta `H100-3-EMPAQUETADO/REPRODUCIR-PAQUETE.py` del ZIP exige su manifiesto completo y debe ejecutarse sobre una extracción íntegra de ese ZIP. No se invoca sobre esta selección ni se altera su manifiesto para fingir una distribución completa. El ZIP original de 148.597.728 bytes no se incluye en Git. Su entrega pública o como activo de versión queda pendiente.
