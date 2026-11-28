# MOSAICO-100

**A. Peña · Investigador independiente / Independent researcher**

Un verificador diofántico universal de cien operaciones aritméticas mediante mosaicos, con certificados Lean y manuscritos en español e inglés.

| Presentación | Testigos positivos | Igualdades | Sumas | Restas | Productos |
|---|---:|---:|---:|---:|---:|
| Original, DAG con reutilización | 45 | 28 | 28 | 16 | 56 |
| AM, sin compartir resultados entre ecuaciones | 145 | 128 | 44 | 0 | 56 |

Para e,p positivos, el programa de código e emite p si y sólo si existe una asignación positiva común que satisface el sistema correspondiente. Las constantes fijas de tamaño arbitrario son hojas gratuitas; comparaciones y dominio quedan fuera del presupuesto aritmético declarado. Las cotas superiores son m_DAG ≤ 100 y m_AM ≤ 100. No se afirma optimalidad ni prioridad histórica específica. El compilador general de teorías conserva una justificación escrita fuera del kernel.

## Lectura

- [Español v0.4, texto de referencia](es/v0.4/MOSAICO-100-MANUSCRITO-v0.4.md).
- [English v0.2, manuscript and six supplements](en/v0.2/MOSAICO-100-MANUSCRIPT-en-v0.2.md).
- [Cotejo bilingüe y límites de la revisión](en/v0.2/REVISION-BILINGUE-en-v0.2.md).
- [Datos y código](es/v0.4/DISPONIBILIDAD-DATOS-Y-CODIGO.md).
- [Réplica Windows documentada](ACTA-REPLICA-WINDOWS-v0.4.md).
- [Preparación editorial](PREPARACION-EDITORIAL-v0.4.md).
- [Reproducción desde este repositorio](REPRODUCIR.md).
- [Procedencia y diferencias respecto del ZIP sellado](provenance/README.md).

El español y el inglés importados mantienen sus bytes y manifiestos. Los JSON, las fuentes del núcleo y el suplemento externo AM-v1 conservan su procedencia. El repositorio incluye una selección suficiente de fuentes e insumos para la receta fría del núcleo de 207 módulos, los diez adicionales y el suplemento, sin objetos .olean precompilados. Esa selección no es el ZIP científico completo de 2.175 archivos ni una reproducción de toda la cadena histórica de 300 módulos.

## Borradores LaTeX

[Fuentes y receta de compilación](latex/README.md): español e inglés, con referencias, apéndices y suplementos. Compilación con XeLaTeX:

```powershell
python -X utf8 -B tools/compilar_latex.py
```

## Comprobación local

Python 3.11 o posterior:

```powershell
python -X utf8 -B tools/verificar_repo.py
```

Recompilación nueva, con Lean 4.36.0 ya instalado:

```powershell
python -X utf8 -B tools/reproducir.py --lean "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe" --trabajos 1
```

La verificación de integridad, las comprobaciones editoriales y el cotejo de traducción no ejecutan Lean. La receta de recompilación sí lo ejecuta y crea un directorio nuevo bajo build/. No instala Lean ni usa objetos anteriores del proyecto. Puede necesitar bastante memoria; la réplica Linux documentó aproximadamente 15 GB para Circuito. Véanse REPRODUCIR.md y las actas para el alcance de las ejecuciones anteriores. La nueva integración del lanzador de este repositorio aún no cuenta con una ejecución Lean completa propia.

## Estado editorial

Primera traducción completa y cotejo del coordinador terminados; lectura crítica del inglés por revisores separados pendiente. Claude y Gemini ya no participan en próximas revisiones. Los informes y la contribución histórica de Claude se conservan y acreditan. El suplemento `ComposicionV1Claude.lean` está fuera del sello H100-3.

Este repositorio se crea privado. No se ha fijado licencia del texto, código o datos ni destino de publicación. No se incorpora automáticamente una licencia a componentes históricos o de terceros. El correo público, las contribuciones detalladas y la declaración final de uso de IA siguen pendientes. La creación del repositorio no equivale a un envío científico ni a una publicación pública.
