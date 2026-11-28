# Reproducir el suplemento AM-v1

Se necesitan Python 3.11 o posterior, Lean 4.36.0 y una extracción completa de H100-3-REPRODUCIBLE.zip. El paquete editorial conserva sólo fuentes de lectura y el suplemento; no contiene toda la biblioteca científica. No se instalan herramientas automáticamente.

## Réplica completa y suplemento

Desde cualquier carpeta, en PowerShell, ajuste las rutas:

```powershell
python -X utf8 -B "D:\Trabajo\manuscrito-h100-v0.4\material-tecnico\reproducir_am_v1.py" `
  --proyecto "D:\Trabajo\H100-3-extraido" `
  --lean "D:\Herramientas\lean-4.36.0\bin\lean.exe" `
  --salida "D:\Trabajo\replica-AM-v1-v03" `
  --recompilar
```

El programa verifica los dos JSON, la fuente nueva y la versión de Lean; ejecuta la receta distribuida sin modificarla, con un trabajador; identifica el recibo recién producido; compila ComposicionV1Claude sobre esa biblioteca y guarda comando, hashes, salida de axiomas y objeto fuera de las entregas. La salida debe ser un directorio nuevo.

Si ya existe una réplica completa en la misma máquina, sustituya `--recompilar` por `--recibo "RUTA\COMPILACION.json"`, usando el recibo de esa réplica. Los recibos recibidos de Claude conservan rutas de su máquina y no sirven para reutilizar sus objetos aquí. No se debe usar el modo Windows de validación de objetos históricos como sustituto de una compilación fría en Linux.

En Linux se usan los mismos argumentos con rutas POSIX. La receta puede tardar horas. En el ensayo de Claude se observaron 7.606 s para 207 módulos y 113 s para el suplemento. Circuito llegó al límite de unos 6 GiB de memoria residente del contenedor y utilizó unos 8,7 GB adicionales de swap. La réplica terminó después de habilitar 20 GiB de swap y usar un trabajador. Son datos de ese ensayo: no establecen mínimos universales ni un tiempo garantizado. Este lanzador no crea swap ni altera límites del sistema.

## Evidencia existente y límites

[El registro recibido](REGISTRO-COMPOSICION-V1.md) documenta compilación satisfactoria y axiomas de emision_v1 y certificado_v1. El archivo de gestión `revision/CLAUDE-EVIDENCIAS-COMPLETAS.zip` conserva evidencias históricas adicionales, pero no es necesario consultar los informes para leer este procedimiento.

En v0.4 se comprobaron integridad, tablas, correspondencias y el funcionamiento de las opciones del lanzador; no se ejecutó Lean en el entorno editorial. El éxito del ensayo externo no se etiqueta como una recompilación propia. Los objetos pueden diferir entre plataformas aunque las fuentes compilen correctamente.

## Controles añadidos en v0.4

El modo de reutilización coteja las fuentes y objetos actuales de 207+10 módulos, sus versiones, el control de axiomas y la ausencia de pruebas omitidas. El resultado del suplemento exige objeto existente y ambas listas de axiomas presentes y permitidas. Estos controles se ensayan con una réplica sintética íntegra y alteraciones dirigidas; ese ensayo valida el lanzador, no constituye una compilación Lean. La ejecución comunicada por Claude correspondía al lanzador v0.3 anterior a estos cambios.
