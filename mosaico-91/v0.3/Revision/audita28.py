"""Revisión algebraica independiente de MOSAICO-91. Python 3.9 o posterior.
Uso: python audita28.py RUTA     (raíz de la etapa 27 o ZIP)
No ejecuta código del archivo ni requiere Lean. SPDX-License-Identifier: GPL-3.0-only
"""
from collections import Counter
import argparse
import ast
import hashlib
from pathlib import Path
import re
import sys
import zipfile


def exigir(valor, motivo):
    if not valor:
        raise ValueError(motivo)


def leer(ruta):
    """Leer las fuentes desde la raíz o directamente desde el ZIP."""
    tabla = "Referencias/Sistema91.md"
    if ruta.is_dir():
        f = {p.stem: p.read_bytes() for p in (ruta/"lean").glob("*.lean")}
        ref = (ruta/tabla).read_bytes()
    else:
        with zipfile.ZipFile(ruta) as z:
            nombres = z.namelist()
            exigir(len(set(nombres)) == len(nombres), "Rutas duplicadas")
            prefijos = [p[:-len(tabla)] for p in nombres if p.endswith(tabla)]
            exigir(len(prefijos) == 1, "Se esperaba una tabla de referencia")
            base = prefijos[0]
            patron = re.escape(base) + r"lean/([^/]+)\.lean"
            f = {m[1]: z.read(t) for t in nombres if (m := re.fullmatch(patron, t))}
            ref = z.read(base + tabla)
    dec = lambda b: b.decode("utf-8-sig").replace("\r\n", "\n")
    return {n: dec(b) for n, b in f.items()}, dec(ref)


def dependencias(f):
    """Inspección estática del dialecto usado aquí. No es un analizador Lean."""
    orden, activos, externos = [], set(), set()
    def visita(n):
        if n in orden:
            return
        if n not in f:
            externos.add(n)
            return
        exigir(n not in activos, "Ciclo de importación en " + n)
        activos.add(n)
        t = re.sub(r"/-.*?-/|--[^\n]*", "", f[n], flags=re.S)
        exigir(not re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe|"
                             r"implemented_by|run_tac|extern|elab|RepresentaD)\b", t),
               "Revisar declaración o dependencia en " + n)
        for mod in re.findall(r"(?m)^[ \t]*import[ \t]+([^\n]+)", t):
            for dep in mod.split():
                visita(dep)
        orden.append(n)
        activos.remove(n)
    visita("Resultado27")
    exigir(externos == {"Std"}, "Imports externos " + str(sorted(externos)))
    exigir(len(orden) == 146, "Cambió el cierre de importaciones")
    for n in "Sistema CintaMaquina CintaUniversal Fuente Pareja15 Realiza26 Paridad Ecuaciones102 Cambio27 Nucleo27 Coste27 Mapa27".split():
        exigir(n in orden, "Falta " + n)
    digest = hashlib.sha256()
    for n in sorted(orden):
        digest.update((n + "\0" + f[n] + "\0").encode("utf-8"))
    print("Resultado27 importa directa o indirectamente", len(orden)-1, "módulos locales y Std.")
    print("Total del cierre incluido Resultado27", len(orden))
    print("SHA-256 del cierre normalizado", digest.hexdigest())
    print("No se detectaron las palabras vigiladas en el cierre. Este control es textual.")


def existe(f, modulo, texto):
    compacta = lambda s: "".join(s.split())
    exigir(compacta(texto) in compacta(f[modulo]), "Ha cambiado " + modulo + " / " + texto)


def contrato(f):
    existe(f, "Lenguaje27", "abbrev Positivo := {n : Nat // 0<n}")
    existe(f, "Lenguaje27", "if r.suma then v r.a+v r.b=v r.c else v r.a*v r.b=v r.c")
    existe(f, "Lenguaje27", "| [] => True | r::rs => cumpleA v r ∧ cumpleListaA v rs")
    existe(f, "Sistema", "def coste (S : Sistema) := S.filas.length")
    existe(f, "Sistema", "∃ y : Fin S.n → Positivo, cumpleListaA (S.valor e p y) S.filas")
    existe(f, "Sistema", "∀ W, Cinta.CE W → ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0 < p → (W p ↔ S.admite e p)")
    existe(f, "Sistema", "∃ S : Sistema, S.correcto ∧ S.universal ∧ S.coste ≤ k")
    existe(f, "CintaMaquina", "∃ n, ∃ M : Maquina n, ∀ p : Nat, 0 < p → (W p ↔ enumera M p)")
    existe(f, "CintaMaquina", "def enumera (M : Maquina n) (p : Nat) := ∃ t, p ∈ eventos M (instante M t)")
    existe(f, "Resultado27", "noncomputable def mosaico : Sistema := sistema (E23.Puerto.clave E26.Realiza.realiza)")
    existe(f, "Resultado27", "theorem cota91 : Cota 91 := ⟨mosaico,formato91,universal91,")
    existe(f, "Coste27", "def sistema (c : Clave) : Sistema := ⟨104,[1,2,3,4,c.theta,c.K,c.U,c.E,c.S],filas⟩")
    print("Se detectaron las cláusulas esperadas de CE, universalidad, admisión y coste.")


# Polinomios enteros dispersos. Cada clave es una tupla ordenada de variables.
class P(dict):
    def __add__(self, otro):
        res = P(self)
        for m, c in otro.items():
            res[m] = res.get(m, 0) + c
            if not res[m]:
                del res[m]
        return res

    def __neg__(self):
        return P({m: -c for m, c in self.items()})

    def __sub__(self, otro):
        return self + (-otro)

    def __mul__(self, otro):
        res = P()
        for m, c in self.items():
            for n, d in otro.items():
                k = tuple(sorted(m+n))
                res[k] = res.get(k, 0) + c*d
        return P({m:c for m,c in res.items() if c})

    def sustituir(self, env):
        res = P()
        for m, c in self.items():
            t = numero(c)
            for n in m:
                t = t * env.get(n, var(n))
            res += t
        return res


def numero(n):
    return P({(): n}) if n else P()


def var(x):
    return P({(x,): 1})


def poli(s, env):
    # Sólo nombres conocidos, enteros y las tres operaciones. Nunca usa eval.
    ops = {ast.Add: P.__add__, ast.Sub: P.__sub__, ast.Mult: P.__mul__}
    def interpreta(t):
        if isinstance(t, ast.BinOp):
            return ops[type(t.op)](interpreta(t.left), interpreta(t.right))
        if isinstance(t, ast.Name):
            return env[t.id]
        if isinstance(t, ast.Constant) and type(t.value) is int:
            return numero(t.value)
        raise ValueError("Sintaxis inesperada en " + s)
    return interpreta(ast.parse(s.strip(), mode="eval").body)


def ecuacion(s, env):
    a, b = s.split("=")
    return poli(a, env) - poli(b, env)


def canon(p):
    # El lado elegido como izquierdo es irrelevante.
    exigir(bool(p), "Ecuación idéntica tras eliminar")
    return tuple(sorted((p if p[min(p)] > 0 else -p).items()))

def filas(f, ref):
    nombres = ["e","p"] + [f"y{i}" for i in range(2,107) if i != 42]
    nombres += "1 2 3 4 theta K U E S".split()
    sec = f["Coste27"].split("def filas : List FilaA := [")[1].split("]")[0]
    sec = re.sub(r"--[^\n]*","",sec)
    datos = re.findall(r"⟨(true|false),(\d+),(\d+),(\d+)⟩", sec)
    exigir(re.sub(r"\s","",sec) == ",".join("⟨"+",".join(d)+"⟩" for d in datos),
           "Elemento no interpretado en filas")
    ref_orden = [int(n) for n in re.findall(r"(?m)^\| A(\d{3}) \|",ref)]
    exigir(ref_orden == [n for n in range(1,93) if n != 3] and len(datos)==91, "Numeración")
    md = {}
    for i,eq in re.findall(r"(?m)^\| A(\d{3}) \| \$(.*?)\$ \|$",ref):
        eq = eq.replace(r"\cdot","*").replace(r"\Theta","theta").replace(" ","")
        md[int(i)] = re.sub(r"y_\{(\d+)\}",r"y\1",eq)
    lista, uso, ops = {}, {}, Counter()
    for idx, (op,i,j,k) in zip(ref_orden,datos):
        a,b,c = (nombres[int(v)] for v in (i,j,k))
        signo = "+" if op == "true" else "*"
        ops[signo] += 1
        for t in (a,b,c):
            uso.setdefault(t,[]).append(idx)
        lista[idx] = a + signo + b + "=" + c
        exigir(lista[idx]==md[idx],f"No coincide A{idx:03}")
    exigir(ops=={"+":38,"*":53} and set(uso)==set(nombres), "Coste o identificadores")
    exigir((uso["e"],uso["p"],uso["y41"])==([4],[2,2],[2,4]), "Aparición de parámetros")
    exigir((lista[2],lista[4])==("p*p=y41","e*y41=y43"), "Acoplamiento")
    print("91 filas en orden, 38 sumas y 53 productos. Coincidencia con la tabla sin leer comentarios Lean.")
    print("115 identificadores utilizados. e sólo en A004, p sólo en A002, y41 sólo en ambas.")
    return lista, {x:var(x) for x in nombres if not x.isdigit()}


def objetivos(f, env):
    # Nombres de las 16 incógnitas principales del prefijo.
    basicos = "R W J gr gd t u G C gc X Y Q a b m".split()
    ib = list(range(2,14)) + [40,58,62,65]
    base = dict(zip(basicos,[var(f"y{i}") for i in ib]))
    x = dict(base, d=env["e"]*env["p"]*env["p"])
    for t in "theta U E S K".split():
        x[t] = env[t]
    salida = f["Salida26"].replace("c.","")
    datos = salida.split("def Datos ")[1].split(":=",1)[1].split("def cierre")[0]
    rel = [s for s in datos.split("∧") if "=" in s]
    exigir(len(rel)==8, "Datos")
    for n, v, r in [("A", "A", None), ("izq","a","A c R W X"), ("der","b",None)]:
        expr = salida.split("def "+n+" ")[1].split(":=",1)[1].splitlines()[0]
        if r:
            expr = expr.replace(r,"A")
        if n=="A":
            x[n] = poli(expr,x)
        else:
            rel.append(v+"="+expr)
    existe(f,"Tramo26","b=der J G Y C gr ∧ m=a+2*b")
    rel.append("m=a+2*b")
    pref = [ecuacion(s,x) for s in rel]

    # Sólo los 25 campos usados de Datos29 y las variables a, m, J.
    omitidos = {11,15,16,25}
    iz = [i for i in range(29) if i not in omitidos]
    term = f["Ecuaciones102"].split("def Eqs102 ")[1].split(":=",1)[1].split("def Literal102")[0]
    exigir({int(i) for i in re.findall(r"d\.z(\d+)",term)}==set(iz),"Campos de Eqs102")
    existe(f,"B22LiteralNuevo","def Pos29 (d : Datos29) : Prop := " +
           " ∧ ".join(f"0<d.z{i}" for i in range(29)))
    z = {f"z{i}":var(f"y{j}") for j,i in enumerate(iz,15)}
    z.update(n=base["a"],m=base["m"],J=base["J"])
    existe(f,"B4","def D (a : Int) := a*a-1")
    existe(f,"B22Desempate","def moduloD (t P : Int) := D (t+P) - (t-P)*(t-P)")
    existe(f,"Eqs117","def factor117 (a v : Int) := (a-1)*(((a*a)-1)*(v*v))")
    existe(f,"Eqs117","def coef117 (a v : Int) := (factor117 a v)*(factor117 a v-2)")
    z["modD"] = poli("4*z0*z4-1",z)
    z["fac"] = poli("(z0+z4-1)*((z0+z4)*(z0+z4)-1)*z10*z10",z)
    z["coef"] = poli("fac*(fac-2)",z)
    term = term.replace("d.","").replace("coef117 (z0+z4) z10","coef").replace("moduloD z0 z4","modD")
    hist = [ecuacion(s,z) for s in term.split("∧")]
    exigir(len(hist)==17,"Número de ecuaciones de Eqs102")
    return pref, hist


def elimina(filas_, env, ini, fin, pivotes, esperadas):
    actuales = {i:ecuacion(s,env) for i,s in filas_.items() if ini<=i<=fin}
    formulas = {}
    nombres = {"y"+str(i) for i in pivotes}
    for i,j in pivotes.items():
        y = f"y{i}"
        p = actuales.pop(j).sustituir(formulas)
        c = p.get((y,),0)
        exigir(abs(c)==1, f"A{j:03} no despeja {y} con coeficiente unidad")
        expr = numero(-c)*(p-numero(c)*var(y))
        exigir(not any(t in nombres for m in expr for t in m), "Orden de sustitución para "+y)
        formulas[y] = expr
    residuos = {j:p.sustituir(formulas) for j,p in actuales.items()}
    dic = {canon(p):j for j,p in residuos.items()}
    exigir(Counter(map(canon,residuos.values())) == Counter(map(canon,esperadas)),
           f"Discrepancia algebraica entre A{ini:03} y A{fin:03}")
    print("Eliminadas",len(pivotes),"incógnitas. Igualdades recuperadas",len(esperadas))
    print("Filas residuales en el orden del modelo", " ".join(f"A{dic[canon(p)]:03}" for p in esperadas))
    return formulas


def principal(ruta):
    f,ref = leer(ruta)
    dependencias(f)
    contrato(f)
    lista,env = filas(f,ref)
    pref,hist = objetivos(f,env)
    # Variable -> fila usada para despejarla. Los índices son históricos.
    a = {41:2,43:4,44:8,45:10,46:11,47:12,48:13,49:15,50:17,51:18,52:19,
         53:20,14:21,54:22,55:23,56:24,57:25,59:27,60:28,61:29,63:31,64:33}
    b = {66:35,67:36,68:37,69:38,70:42,71:40,72:43,73:44,74:45,75:48,76:49,
         77:50,78:51,79:52,80:53,81:56,82:57,83:58,84:60,85:61,86:62,87:63,
         88:64,89:65,90:66,91:69,92:71,93:73,94:74,95:75,96:77,97:80,98:81,
         99:82,100:83,102:85,103:86,101:87,104:88,105:89,106:90}
    print("Prefijo comparado con Datos, izq, der y m=a+2b")
    u = elimina(lista,env,1,34,a,pref)
    print("Terminal comparada con Eqs102. Campos inactivos de Datos29 en 11, 15, 16 y 25.")
    v = elimina(lista,env,35,92,b,hist)
    exigir(len(u)==22 and len(v)==41 and not (u.keys() & v.keys()), "Partición")
    # Un certificado de positividad suficiente. Las cotas que se usan aquí se
    # justifican matemáticamente en el dictamen, no se deducen en Python.
    pos = {n:numero(1)+var(n) for n in env}
    pos["y2"] = numero(17)+var("y2")
    pos["y15"] = numero(2)+var("y15")
    pos["y19"] = pos["y15"]+numero(1)+var("diferencia")
    for nombre,p in {**u,**v}.items():
        q = p.sustituir(pos)
        exigir(q.get((),0) >= 1 and min(q.values()) >= 1, "Positividad de " + nombre)
    print("63 expresiones positivas por coeficientes si y2>=17, y15>=2, y19>y15 y las demás variables son positivas.")
    print("Resultado algebraico", len(lista), "=", len(u)+len(v), "despejes +", len(pref)+len(hist), "igualdades.")
    print("Este cálculo no comprueba por sí solo la universalidad ni las pruebas Lean.")


if __name__=="__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8",newline="\n")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ruta",type=Path)
    principal(cli.parse_args().ruta)

