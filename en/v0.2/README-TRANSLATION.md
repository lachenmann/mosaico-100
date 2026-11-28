---
title: "MOSAICO-100 — English edition v0.2"
language: en
status: complete-first-translation-coordinator-collation-completed
source-language: es
source-version: "0.4"
translation-version: "0.2"
date: 2026-11-28
author-display: "A. Peña"
affiliation-display: "Independent researcher"
---

# English edition v0.2

[Main manuscript](MOSAICO-100-MANUSCRIPT-en-v0.2.md) · [Bilingual review record, in Spanish](REVISION-BILINGUE-en-v0.2.md) · [Conservation checks](TRANSLATION-CHECKS.json).

This edition completes the first English translation of the frozen Spanish v0.4 main text and its six mathematical supplements. It includes the abstract, §§1–12, references, Appendices A–D and S1–S6. It incorporates a coordinator's bilingual collation; no independent reviewer has yet reviewed this English edition. It is not a journal submission or a new Lean certificate.

Canonical location: `03_Articulo/MOSAICO-100/en/v0.2/`. English supplements are local. Links to JSON artifacts, Lean sources, compilation records and data availability retain the Spanish reference tree at `../../es/v0.4/` (or `../../../es/v0.4/` from a supplement). The reading ZIP contains this English folder and is not self-contained for those dependencies or Lean compilation. Extract it alongside the existing Spanish tree, keeping `en/v0.2/` in the MOSAICO-100 root.

## Supplements

- [S1. From the outputting program to the MOSAICO-100 system](apendices/S1-SIMULACION-Y-MOSAICOS.md).
- [S2. Pell relations, coefficient extraction and binary scale](apendices/S2-PELL-Y-COEFICIENTES.md).
- [S3. From an effective presentation to a v1 program](apendices/S3-PUENTE-EFECTIVO.md).
- [S4. Interpreter and prologue ROM](apendices/S4-ROM.md).
- [S5. An executable translator to the v1 numbering](apendices/S5-COMPILADOR-DE-CINTA.md).
- [S6. Hypotheses and correspondence between the text and Lean](apendices/S6-MAPA-DE-DEMOSTRACION.md).

The source texts are unchanged Spanish v0.4. Their individual hashes and English counterparts appear in TRANSLATION-CHECKS.json. The main source hash is `64d4e4bab2047f2d3eb3d7f965ee5914e2f72092eed188f720c5c65a6724dec5`. The prior English v0.1 is preserved.

## Translation conventions

`Emite`, namespaces, Lean declarations, code spans, filenames, JSON keys and hashes remain literal. Output translates emisión; positive integer witness translates testigo positivo; tiling translates mosaico; gate translates puerta; wire translates hilo. Support disjunción is disjointness, not logical disjunction. Verificador físico is concrete verifier and puerto de Pell is Pell subsystem. In S3, registro of derived formulas is a record, distinguished from a machine register.

Text inside mathematical cases is translated only for otherwise, odd and even. All mathematical expressions are retained with their multiplicities; English syntax may move an inline expression relative to its neighbors. The S4 ROM retains literal instruction labels `salta`, `acepta`, `rechaza`, with an English glossary. The name `pila` in S5's formula remains literal and is explained as the stack value. Executable commands are unchanged.

## Checks and scope

Run `python check_translation.py` from this canonical folder. For another location, supply `--spanish-root PATH_TO_SPANISH_V04`. The script requires the reference texts; it does not fetch files or run Lean. It checks all seven documents, conservation of 1,505 mathematical expressions (871 in supplements), display-formula order, source code spans and hash occurrences. It also checks unchanged equation/gate/AM rows, all 226 ROM rows, S5's command block, and ten internal English links. Eight links into the sealed Spanish tree are recorded as external dependencies, not claimed as files bundled in this folder.

These checks do not prove semantic equivalence of prose or independently reverify mathematics. The bilingual record lists the critical hypotheses collated by the coordinator. Independent critical review of the English text remains pending.

## Later reproducibility evidence and publication metadata

The project owner's Windows Lean 4.36.0 clean-rebuild transcript, received after the Spanish freeze, records success for 207 core modules, ten additional modules and the AM-v1 supplement. Its two terminal theorems use only `propext`, `Classical.choice` and `Quot.sound`, and the supplement object hash matches the Linux result. See the [Windows replica record](../../ACTA-REPLICA-WINDOWS-v0.4.md). This later evidence remains separate from the translated historical account in §10 and S6. A submission edition should incorporate it through a recorded change in both languages.

The confirmed author display is A. Peña and affiliation is Independent researcher. Correspondence address, ORCID, detailed human contributions, the final AI-assistance declaration, licenses, permanent deposition and publication venue remain undecided. No license has been assigned and no public deposition or journal submission has occurred in this step.
