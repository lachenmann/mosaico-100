# Registro de compilación y axiomas: ComposicionV1Claude.lean

Fecha UTC: 2026-11-27T04:24:15Z
Lean: Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
SHA-256 binario lean: db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00
Directorio de trabajo: /home/claude/f2/build (necesario: el elab lee H100-3/agentes/E/MOSAICO-100-AM-v1.json)
LEAN_PATH: /home/claude/f2/build/H100-3/formalizacion-lean/replicas/paquete-20261127T015750462720Z:/home/claude/f2/build/H100-3/agentes/E/replica-paquete-20261127T015750462720Z/objetos
  - /home/claude/f2/build/H100-3/agentes/E/replica-paquete-20261127T015750462720Z/objetos = objetos de la réplica fría de 207 (ACTA.json: ok=207)
  - /home/claude/f2/build/H100-3/formalizacion-lean/replicas/paquete-20261127T015750462720Z = objetos de los 10 módulos adicionales recompilados

## Comando
```
LEAN_PATH=$A:$C /home/claude/f2/lean/lean-4.36.0-linux/bin/lean -j 1 --root=/home/claude/f2/control -o /home/claude/f2/control/recompilacion-20261127T042222Z/ComposicionV1Claude.olean /home/claude/f2/control/ComposicionV1Claude.lean
```

## Resultado
Código de salida: 0
Duración (s): 113.17
SHA-256 fuente: cff8fbbba949450f530c85511a552c998f4a124f9a29e1845e7032a2afc08fb1
SHA-256 objeto: 93022762db9e505480aea3f8de97e3958eb3b922059a6351333f06f53d993ed8
SHA-256 JSON v1 leído: 65bfceac85ba3704e9187156cf7cbe29eb4438b2f579d13bad73451228c2770f
SHA-256 JSON AM leído (vía AMLiteral): e42a0180c381e8583d445768d2868532f71aee34f1d068bbf1192c20750005e5
Construcciones prohibidas en la fuente (sorry/admit/native_decide/axiom): 0

## Salida íntegra de Lean (incluye #print axioms)
```
'RevisorClaude.emision_v1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RevisorClaude.certificado_v1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Axiomas
- RevisorClaude.emision_v1: [propext, Classical.choice, Quot.sound]
- RevisorClaude.certificado_v1: [propext, Classical.choice, Quot.sound]

Ninguna advertencia ni error: sí
