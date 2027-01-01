#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""MOSAICO-91 · Etapa 29 · Comparación sintáctica con MOSAICO-100 AM.

Control independiente. Funciona sin red, con Python 3.9+ y su biblioteca estándar.
Datos de incidencia de A. Peña, Un verificador diofántico universal de cien
operaciones aritméticas mediante mosaicos, versión española 0.4, 2026.
https://aixiv.online/abs/2612.01861
Apéndices A y D (se preserva la numeración particular de MOSAICO-100)
https://github.com/lachenmann/mosaico-100/blob/683f43e81e554ec6f92fe714ead4410a5bae8f07/es/v0.4/MOSAICO-100-MANUSCRITO-v0.4.md
Objeto Git 370948a4ebf88f8899ae5139b660db1187c7ef52
Materialización de los datos cotejada con los apéndices
https://github.com/lachenmann/mosaico-100/blob/683f43e81e554ec6f92fe714ead4410a5bae8f07/es/v0.4/artefactos/MOSAICO-100-AM.json
Objeto Git 7855099dbd5e52847944ac1cc717b848d20185ac

Se incluyen exclusivamente operaciones e índices numéricos. Las constantes
se tratan como hojas fijas. Sus magnitudes no intervienen en la identificación
de los hilos. El control verifica la conversión de sintaxis y el recuento.
La prueba de universalidad de la fuente queda fuera de su alcance.

python compara_am100.py
python compara_am100.py --json
python compara_am100.py --fuente MOSAICO-100-AM.json
"""
import argparse
import json
from collections import Counter
from pathlib import Path

FIJOS = {0, 1, *range(47, 59)}
HILOS = set(range(159))
TESTIGOS = HILOS - FIJOS

# Fila, operación, primer operando, segundo operando, tercer miembro.
ARITMETICA = """
A001 * 48 12 59
A002 + 49 60 2
A003 + 0 1 61
A004 * 61 61 62
A005 + 62 0 63
A006 + 63 64 2
A007 * 2 7 65
A008 * 3 8 66
A009 + 47 67 2
A010 * 9 67 68
A011 + 47 69 3
A012 * 10 67 70
A013 + 47 71 4
A014 + 48 72 2
A015 * 72 12 73
A016 + 63 73 74
A017 + 11 13 75
A018 + 14 15 76
A019 * 50 10 77
A020 * 3 53 78
A021 * 2 52 79
A022 + 51 79 80
A023 + 80 78 81
A024 * 14 81 82
A025 + 10 4 83
A026 * 55 83 84
A027 * 56 10 85
A028 + 85 16 86
A029 * 4 16 87
A030 + 87 14 88
A031 * 4 88 89
A032 + 89 9 90
A033 * 4 84 91
A034 + 91 15 92
A035 * 4 92 93
A036 + 93 59 94
A037 * 54 11 95
A038 + 9 95 96
A039 * 3 46 97
A040 + 97 96 98
A041 * 48 94 99
A042 + 90 99 100
A043 + 48 100 101
A044 * 100 101 102
A045 * 17 17 103
A046 * 18 18 104
A047 * 102 104 105
A048 * 4 19 106
A049 * 100 106 107
A050 + 47 108 103
A051 * 20 20 109
A052 * 21 21 110
A053 * 108 110 111
A054 + 47 111 112
A055 * 100 22 113
A056 + 17 21 114
A057 * 114 114 115
A058 + 47 116 115
A059 * 23 23 117
A060 * 24 24 118
A061 * 116 118 119
A062 + 47 119 120
A063 * 21 25 121
A064 * 26 26 122
A065 * 27 27 123
A066 * 116 123 124
A067 + 47 124 125
A068 + 47 126 114
A069 * 126 124 127
A070 + 48 128 127
A071 * 127 128 129
A072 * 29 29 130
A073 * 30 30 131
A074 * 129 131 132
A075 + 47 132 133
A076 * 118 31 134
A077 * 26 34 135
A078 + 135 24 136
A079 * 24 35 137
A080 + 100 137 138
A081 * 36 36 139
A082 * 37 37 140
A083 * 116 140 141
A084 + 47 141 142
A085 * 100 38 143
A086 + 90 143 144
A087 + 37 145 23
A088 + 17 146 21
A089 * 146 146 147
A090 + 147 148 116
A091 * 146 37 149
A092 + 149 150 36
A093 * 148 41 151
A094 * 4 40 152
A095 + 151 152 153
A096 * 57 43 154
A097 + 58 155 154
A098 * 155 152 156
A099 + 156 157 148
A100 + 157 158 152
"""

# Comparación, hilo de la izquierda, hilo de la derecha.
PARES = """
E01 60 5
E02 64 6
E03 65 3
E04 66 4
E05 68 69
E06 70 71
E07 74 11
E08 75 9
E09 76 77
E10 86 82
E11 14 98
E12 108 105
E13 18 107
E14 109 112
E15 21 113
E16 117 120
E17 24 121
E18 122 125
E19 130 133
E20 27 134
E21 30 136
E22 30 138
E23 139 142
E24 37 144
E25 145 39
E26 150 153
E27 157 44
E28 158 45
"""


def exige(condicion, mensaje):
    if not condicion:
        raise ValueError(mensaje)


def datos():
    filas = [(i, op, int(a), int(b), int(c))
             for i, op, a, b, c in map(str.split, ARITMETICA.strip().splitlines())]
    pares = [(i, int(a), int(b)) for i, a, b in map(str.split, PARES.strip().splitlines())]
    exige([r[0] for r in filas] == [f"A{i:03d}" for i in range(1, 101)], "Numeración A")
    exige([r[0] for r in pares] == [f"E{i:02d}" for i in range(1, 29)], "Numeración E")
    exige(all({a, b, c} <= HILOS for _, _, a, b, c in filas), "Hilo fuera del dominio")
    exige(all({a, b} <= TESTIGOS for _, a, b in pares), "Igualdad sobre un hilo fijo")
    exige(Counter(r[1] for r in filas) == {"+": 44, "*": 56}, "Operaciones de origen")
    return filas, pares


def coteja_fuente(ruta, filas, pares):
    # El modo de texto evita convertir las grandes constantes decimales a enteros.
    obj = json.loads(ruta.read_text(encoding="utf-8-sig"), parse_int=str)
    exige(list(map(int, obj["parametros"])) == [0, 1], "Parámetros de la fuente")
    exige(list(map(int, obj["hilos_constantes"])) == list(range(47, 59)), "Constantes")
    exige(sorted(map(int, obj["testigos"])) == sorted(TESTIGOS), "Testigos")
    exige([(r["id"], r["operacion"], int(r["a"]), int(r["b"]), int(r["c"]))
           for r in obj["ecuaciones_aritmeticas"]] == filas, "Filas aritméticas")
    exige([(r["id"], int(r["a"]), int(r["b"]))
           for r in obj["comparaciones"]] == pares, "Comparaciones")


def cociente(pares):
    # Primera vía. Sustituir cada par de etiquetas en toda la lista de hilos.
    representante = list(range(len(HILOS)))
    vecinos = {h: set() for h in HILOS}
    for i, a, b in pares:
        vecinos[a].add(b)
        vecinos[b].add(a)
        u, v = sorted((representante[a], representante[b]))
        exige(u != v, f"Par redundante en {i}")
        representante = [u if t == v else t for t in representante]

    # Segunda vía. Cada componente conexa debe ser una clase exactamente.
    pendientes = HILOS.copy()
    while pendientes:
        pila = [min(pendientes)]
        componente = set()
        while pila:
            h = pila.pop()
            if h not in componente:
                componente.add(h)
                pila.extend(vecinos[h])
        minimo = min(componente)
        exige(componente == {h for h in HILOS if representante[h] == minimo},
              f"Componente distinta de la sustitución para {minimo}")
        pendientes -= componente
    exige(all(representante[a] == representante[b] for _, a, b in pares), "Pares")
    exige(all(representante[h] == h for h in FIJOS), "Hilos fijos")
    return representante


def mide(filas, pares):
    rep = cociente(pares)
    nuevas = [(i, op, rep[a], rep[b], rep[c]) for i, op, a, b, c in filas]
    clases = set(rep)
    usadas = {h for _, _, *terna in nuevas for h in terna}
    inactivas = sorted(clases - usadas)
    exige(len(clases) == 131 and FIJOS <= usadas, "Número de clases o hilos fijos")
    exige(inactivas == [28, 32, 33, 42], "Testigos inactivos")
    exige(len(usadas - FIJOS) == 113, "Número de testigos activos")
    exige(len({(op, min(a, b), max(a, b), c) for _, op, a, b, c in nuevas}) == 100,
          "Repetición de fila salvo conmutatividad")
    ops = Counter(r[1] for r in nuevas)
    exige(ops == {"+": 44, "*": 56}, "Coste del cociente")
    return {
        "origen": {"hilos": len(HILOS), "testigos": len(TESTIGOS),
                   "igualdades": len(filas) + len(pares), "pares": len(pares)},
        "cociente": {"clases": len(clases), "testigos": len(clases - FIJOS),
                      "inactivas": inactivas, "testigos_activos": len(usadas - FIJOS),
                      "sumas": ops["+"], "productos": ops["*"], "filas": len(nuevas)},
        "representante_por_hilo": rep,
        "filas_sustituidas": nuevas,
    }


def main():
    parser = argparse.ArgumentParser(description="Control de las igualdades AM de MOSAICO-100")
    parser.add_argument("--json", action="store_true", help="Volcar también el mapa y las 100 filas")
    parser.add_argument("--fuente", type=Path, help="Cotejar además el JSON original local")
    args = parser.parse_args()
    filas, pares = datos()
    if args.fuente:
        coteja_fuente(args.fuente, filas, pares)
    resultado = mide(filas, pares)
    resultado["cotejo_externo_ejecutado"] = args.fuente is not None
    if args.json:
        print(json.dumps(resultado, indent=2))
    else:
        if args.fuente:
            print("OK - Coinciden todos los indices y operaciones del archivo externo.")
        for clave in ("origen", "cociente"):
            print(clave, json.dumps(resultado[clave]))
        print("OK - Sustitucion y componentes conexas coinciden en los 159 hilos.")


if __name__ == "__main__":
    main()

