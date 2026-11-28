> Registro de v0.2, superado por la reproducción fría de Claude. Para v0.3, véase [REPRODUCIR-AM-V1.md](REPRODUCIR-AM-V1.md).

# Reproducción fría independiente — receta pendiente de ejecutar

Se conserva como pendiente. Esta revisión no ha ejecutado Lean y no entrega un recibo nuevo de kernel.

1. Extraer el ZIP científico **H100-3-REPRODUCIBLE.zip** en una carpeta nueva. El ZIP de manuscrito no contiene las dependencias necesarias para compilar.
2. Verificar que la versión instalada sea Lean 4.36.0. El lanzador comprueba la versión y permite indicar el binario con `--lean`; no instala herramientas.
3. Desde la raíz de la extracción ejecutar:

```powershell
python -X utf8 -B H100-3-EMPAQUETADO/REPRODUCIR-PAQUETE.py --recompilar --trabajos 3
```

Si el binario no se encuentra en la instalación reconocida, utilizar su ruta real mediante `--lean`. El modo `--validar-adicionales` sólo recompila los diez adicionales y no satisface la reproducción fría de la base.

La orden `--recompilar` crea salidas nuevas para los 207 módulos y después los diez adicionales, con control tipado y consulta de axiomas. Se deben conservar las actas y los logs realmente producidos, sin reemplazar fallos por un resumen favorable. Ante un fallo, registrar módulo, comando y diagnóstico antes de decidir cualquier corrección.

Fuente científica de referencia: SHA-256 `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba`. Sólo tras una ejecución satisfactoria podrán actualizarse en el manuscrito las afirmaciones relativas a una reproducción independiente.
