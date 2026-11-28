# S6. Hypotheses and correspondence between the text and Lean

This table is a source-reading map, not a new compilation certificate. Types have been checked against sources in the sealed H100-3 distribution. The eleven original copies in `certificados/` and the external supplement `ComposicionV1Claude.lean`, contributed by Claude outside the H100-3 seal, facilitate reading the terminal theorems, but complete dependencies remain in the scientific ZIP.

## 1. Composition sequence

| Manuscript step | Hypotheses that must be available | Located declaration and scope |
|---|---|---|
| Public semantics, §2 | Valid decoded code; reachability from the zero bank; OUT event with positive value. | `H11.Fuente.Emite`, in `Fuente.lean`. Independent of the circuit. |
| From output to rows, Lemma 3 | $e,p>0$ and an actual output. | `H23.Semilla.completoGlobal`, `H100-2.3/via-a/Emision23.lean`: produces $w,N,j$, `Raster0`, $w<N$, binary datum and a bound with a free high bit. |
| From rows to outer witnesses, §7.2 | The preceding raster, $w<N$, exact datum and bound $d<2^{w-1}$. | `H23.Mosaico.aModelo`, `H100-2.3/via-a/CompletaSem23.lean`. The constructive direction does not start merely from an arbitrary tile list. |
| Reading a model, §§5 and 7.1 | `Modelo e p x`, containing positivity and the interpreted concrete equations. | `H23.Mosaico.deModelo`, `H100-2.3/direccion/LecturaSem23.lean`: produces a raster and exact equality with the input. |
| From raster to output, Lemma 3 | A raster of the fixed table, datum and $e,p>0$. | `H23.Semilla.sonidoSemilla`, `H100-2.3/via-a/Emision23.lean`. Does not add $w\mid N$. |
| Pell system, reading, Lemma 5 | $a>0$, $1<J\le a+1$, positive coordinates and `Literal102 a b J`. | `H23.Puerto.reflejado_sonido`, `H100-2.3/via-b/Puerto102.lean`: disjointness of $a,b$ and $J$ a power of two; no assumption of even $b$. |
| Pell system, construction, Lemma 5 | $a\ge2$, even $b$, $1<J\le a+1$, disjointness and $J$ a power of two. | `H23.Puerto.reflejado_completo`, same file. The domain difference explains making $L\ge3$ explicit in v0.2. |
| Equation correspondence with the JSON | 45 positive coordinates and leaf assignment. | `H23.Fisico100.modeloFisico`, `H100-2.3/via-b/ModeloFis100.lean`. |
| Theorem 1 | Only $e,p>0$ besides quantified witness existence. | `H23.Terminal.emision` and `certificado`, in `Certificado100.lean`; the latter includes order and count of the same DAG. |
| Magnitude signs, Lemma 6 | Positive leaves, constants 1,2,3,4 with their values, sufficient threshold, original gates and comparisons. | `H100AM.positividad`, in `AMSignos.lean`; `AMCertificado.lean` verifies these premises for the concrete circuit. |
| Exact long index | $a>0$, $J>0$ and `Literal102 a b J d`. | `H100AM.indice_exacto`, in `AMIndice.lean`: $z_4=Y_{a+2b+1}(z_0)$. Not confused with the index of the initial point in base $m+1$. |
| Algebraic normalization | Arbitrary integer assignment of wire values; not positivity of all original values. | `H100AM.equivalencia_algebraica` and `comp_cambia`, in `AMAlgebra.lean`. |
| Theorem 2 | $e,p>0$; signs of magnitudes are proved within the constructive direction. | `H100AM.equivalencia_existencial`, `misma_emision`, in `AMCertificado.lean`. |
| Literal AM and cost | Import of canonical JSON B, checked against the distributed copy. | `H100AM.literal_coincide`, `mismas_constantes`, `emision_literal`, `certificadoAM`, in `AMLiteral.lean`. |
| AM-v1 | Any integer assignment to leaves and fixed renumbering. | `H100AMV1E.equivalencia`, `cuenta`, `todas_hojas`, in `AMVerificadorV1.lean`. Terminal theorem `RevisorClaude.certificado_v1`, in the new supplement, fixes parameters, positive witnesses and constants read from the JSON and composes the equivalence with output. |

## 2. Two Pell points that must not be confused

The first point has base $m+1$ and second coordinate divisible by $mJ$; its index is a multiple of $m$ and may grow to satisfy the guard. Its first coordinate is called $t=z_0$.

The second has base $t$ and second coordinate $Y=z_4$. The anchor fixes its index exactly at $m$. To prove only $Y>t$, `indice_signo` uses the weaker property that its index is at least two: E15 excludes $Y_1(t)=1$. Sign normalization does not need to reidentify all long points.

## 3. Formal endpoints of the provability corollary

| Obligation | Declaration / status |
|---|---|
| Word transport and serialization of valid programs | `H24.Puente.positiva`, `texto`, `decodificaCodigo`, in `Puente24.lean`. |
| Suppression of private outputs while preserving public ones | `H24.Puente.proyecta`, same file. |
| Deductive closure and line certificates | `H24.Puente.certificadoDeduccion`, same file, for the abstract presentation type. |
| Stage-bounded recovery | `H24.Puente.recuperacion`, same file. Effective execution requires executable publishers. |
| Public channel and AM | `H103.A.teoremaPublicoAM`, `PuenteAM.lean`. |
| AM and finite replay | `H103.A.certificadoAM_replay`, same file. |
| Uniform translator from an arbitrary calculus description to v1 execution | Written mathematical proof in S3–S5; not fully formalized. It is not replaced by a hidden hypothesis or declared closed in v0.3. |

## 4. What has been checked

Claude rebuilt the 207 core modules and ten additional modules on Linux with Lean 4.36.0 and compiled its controls and AM-v1 composition. The received records support that independent reproduction. Edition v0.3 compared hashes and receipts but did not recompile Lean. The result does not establish binary identity of the entire historical chain: nine objects differ between platforms. Expanded paragraphs of S2 remain written proof except for the explicitly listed kernel scope.

The AM-v1 composition and its axioms are documented in [the received record](../../../es/v0.4/material-tecnico/REGISTRO-COMPOSICION-V1.md). The [supplement procedure](../../../es/v0.4/material-tecnico/REPRODUCIR-AM-V1.md) allows it to be rebuilt after the core and ten additional modules.
