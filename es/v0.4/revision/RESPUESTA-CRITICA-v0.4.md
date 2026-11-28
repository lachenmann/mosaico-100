# Respuesta a la lectura crítica de v0.3 y a los agentes

27 de noviembre de 2026. Se conserva v0.3 y se produce v0.4. No se recompila Lean ni se modifican los cuatro JSON o las doce fuentes Lean. La nueva ejecución comunicada por Claude corresponde al lanzador v0.3 en modo --recibo; no se extrapola al lanzador v0.4 modificado ni a su modo --recompilar.

| Incidencia | Tratamiento |
|---|---|
| V3-01 | §11 define dos mínimos distintos sobre la relación Emite y su numeración: DAG con reutilización y AM independiente; constantes gratuitas, testigos sin número prefijado, dominio y comparaciones fuera del coste. Se afirma ≤100 por separado y no se determina igualdad. |
| V3-02 | El suplemento se separa de los terminales H100-3, se acredita a Claude (Anthropic) y se conserva su espacio de nombres original. §12 y DISPONIBILIDAD-DATOS-Y-CODIGO.md reemplazan los enlaces del cuerpo a los informes por fuentes y registros técnicos. |
| V3-03 | §6 y S2 afirman exclusión general de P impar; el ejemplo numérico sólo ilustra el signo y no cumple la escala del sistema. |
| V3-04 / AE-01 | Teorema 2 describe el verificador que utiliza las operaciones, sin afirmar minimalidad. |
| V3-05 | Se renombra Λ en el ancla, se explicitan d<R y D≤R−1 en §5.3 y se aclara que la réplica 4.36 comprende el núcleo original y AM. |
| V3-06 | La disponibilidad declara que las copias seleccionadas no incluyen todas las definiciones. No se fabrica un extracto incompleto: la distribución científica sigue siendo necesaria. Mejora documental pendiente. |
| V3-07 | El apéndice B precisa la raíz H100-3; la guía exige conservar la carpeta editorial completa. |
| AE-02 / AE-03 | Se corrigen cabeceras de procedencia de S3/S5 y la remisión ambigua de multicinta a una cinta. |
| LM-01 / LM-02 / LM-03 | Se explicitan crecimiento doble, distancia menor que 3/4 para enteros y soporte del selector junto con A≥0. |
| RP-01 | El lanzador técnico incorpora validación de versión, objetos y fuentes actuales 207+10, control y ausencia de pruebas omitidas, antes de importar la biblioteca. |
| RP-02 | Exige objeto existente y ambas impresiones de axiomas permitidos; las conserva estructuradas en el recibo nuevo. |

Los diez ensayos de validación usan una réplica sintética y alteraciones dirigidas. Comprueban aceptación de datos intactos y rechazo de objetos, fuentes, versiones y axiomas alterados. No son una ejecución Lean. El lanzador técnico vigente está en material-tecnico/; la copia de revision/ conserva el código de la ronda anterior como antecedente.

No se aplican aquí la formalización opcional de exclusión de P impar ni la regeneración independiente de fichas. Se mantienen fuera del kernel el compilador general y las cuestiones históricas abiertas. Antes del envío quedan autoría y contribuciones, afiliación, licencia, depósito estable y destino. La versión inglesa se prepara desde el maestro español después de su cierre.
