import Circuito

namespace H12.Prefijo
open H100.Circuito
open Lean Elab Term

inductive Oper where | add | sub | mul
  deriving DecidableEq

def Oper.num : Oper → Nat | .add => 0 | .sub => 1 | .mul => 2
def Oper.nodo : Oper → Nat → Nat → Nodo
  | .add, a,b => .suma a b | .sub,a,b => .resta a b | .mul,a,b => .prod a b
def Oper.int : Oper → Int → Int → Int
  | .add,a,b => a+b | .sub,a,b => a-b | .mul,a,b => a*b

def clave (o : Oper) (a b : Nat) :=
  let (x,y) := if o ≠ .sub ∧ b<a then (b,a) else (a,b)
  (o.num*4096+x)*4096+y

/- El índice inverso propone hilos. Cada uso debe demostrar su descriptor o
   una de las reducciones semánticas del verificador de la etapa anterior. -/
private partial def arbol (xs : Array (Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then mkApp2 (mkConst ``Tabla.hoja) (mkConst ``Nat) (mkNatLit xs[lo]!.2)
  else
    let m := (lo+hi)/2
    mkApp4 (mkConst ``Tabla.rama) (mkConst ``Nat) (mkNatLit xs[m]!.1)
      (arbol xs lo m) (arbol xs m hi)

elab "indicePuertas%" : term => do
  let s ← IO.Process.output {cmd := "python", args := #["-I","-B","-c",
    "import gzip,sys;sys.stdout.buffer.write(gzip.open(sys.argv[1],'rb').read())",
    "circuitos/universal.json.gz"]}
  unless s.exitCode == 0 do throwError "descompresión fallida"
  let j ← IO.ofExcept (Json.parse s.stdout)
  let arr ← IO.ofExcept <| do (← j.getObjVal? "puertas").getArr?
  let mut xs := #[]
  for (g,i) in arr.zipIdx do
    let v ← IO.ofExcept g.getArr?
    let o ← IO.ofExcept v[0]!.getStr?
    let a ← IO.ofExcept v[1]!.getNat?
    let b ← IO.ofExcept v[2]!.getNat?
    let op : Oper ← match o with
      | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | _ => throwError "operación"
    xs := xs.push (clave op a b,599+i)
  let orden := xs.qsort (fun a b => a.1 < b.1)
  return arbol orden 0 orden.size

noncomputable def inversa : Tabla Nat := indicePuertas%

private def nod (o : Oper) (a b : Nat) := if o = .mul ∧ b=596 then .prod b a else o.nodo a b

private theorem nod_val (o : Oper) (a b : Nat) (σ : String → Int) (v : Nat → Int) :
    (nod o a b).eval σ v = o.int (v a) (v b) := by
  cases o <;> by_cases hb : b=596 <;> simp [nod, Oper.int, Oper.nodo, Nodo.eval,hb,Int.mul_comm]

noncomputable def propone (o : Oper) (a b : Nat) : Nat × Regla :=
  let n := nod o a b
  let j := inversa.leer (clave o a b)
  let usual := if json j = n then (j,Regla.directa) else (j,Regla.conmuta)
  match n with
  | .suma x y => if x=595 then (y,.ceroIzq) else if y=595 then (x,.ceroDer) else usual
  | .resta x y => if y=595 then (x,.ceroDer) else usual
  | .prod x y => if x=595 then (x,.ceroIzq) else if y=595 then (y,.ceroDer)
    else if x=596 then (y,.unoIzq) else usual
  | _ => usual

noncomputable def combina (o : Oper) (a b : Nat) : Option Nat :=
  let (j,r) := propone o a b
  if autoriza json j (nod o a b) r then some j else none

theorem combina_correcta (o : Oper) (a b i : Nat) (σ : String → Int)
    (h : combina o a b = some i) :
    valor json σ i = o.int (valor json σ a) (valor json σ b) := by
  obtain ⟨j,r,hr⟩ := (show ∃ j r, propone o a b=(j,r) from ⟨_,_,rfl⟩)
  by_cases ok : autoriza json j (nod o a b) r=true
  · have eq : j=i := by simpa [combina,hr,ok] using h
    rw [←eq, ←nod_val o a b σ (valor json σ)]
    exact paso (fun k => valor_ec json σ k (json_ordenado k)) _ _ _ ok
  · simp [combina,hr,ok] at h

inductive Termino where
  | hilo (i : Nat)
  | op (o : Oper) (a b : Termino)

noncomputable def Termino.eval (σ : String → Int) : Termino → Int
  | .hilo i => valor json σ i
  | .op o a b => o.int (a.eval σ) (b.eval σ)

noncomputable def Termino.ref : Termino → Option Nat
  | .hilo i => some i
  | .op o a b => do combina o (← a.ref) (← b.ref)

theorem Termino.fiel (t : Termino) (σ : String → Int) (i : Nat) (h : t.ref=some i) :
    t.eval σ = valor json σ i := by
  induction t generalizing i with
  | hilo j => simp [Termino.ref] at h; subst i; rfl
  | op o a b ha hb =>
    cases ea : a.ref with
    | none => simp [Termino.ref,ea] at h
    | some x =>
      cases eb : b.ref with
      | none => simp [Termino.ref,ea,eb] at h
      | some y =>
        simp [Termino.ref,ea,eb] at h
        change o.int (a.eval σ) (b.eval σ) = _
        rw [ha x ea,hb y eb]
        exact (combina_correcta o x y i σ h).symm

#print axioms Termino.fiel
end H12.Prefijo
