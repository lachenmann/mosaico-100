import Std

/- MOSAICO-92. Enumeración por máquinas finitas de contadores.
   El modelo externo se define sin importar el decodificador de H100.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Univ

inductive Orden where
  | alto
  | inc (r j : Nat)
  | dec (r z p : Nat)
  | out (r j : Nat)
  deriving DecidableEq, Repr

abbrev Programa := List Orden
abbrev Banco := Nat → Nat

def Destinos (n : Nat) : Orden → Prop
  | .alto => True
  | .inc _ j | .out _ j => j < n
  | .dec _ z p => z < n ∧ p < n

def Admisible (P : Programa) : Prop :=
  0 < P.length ∧ ∀ i ∈ P, Destinos P.length i

def cambia (f : Banco) (r v : Nat) : Banco := fun i => if i = r then v else f i

/-- Un paso de control, con el posible evento de salida en su último campo.
    Una parada o un contador de programa fuera de la tabla no dan ningún paso. -/
inductive Paso (P : Programa) (q : Nat) (f : Banco) : Nat → Banco → Option Nat → Prop where
  | inc {r j} (h : P[q]? = some (.inc r j)) :
      Paso P q f j (cambia f r (f r + 1)) none
  | cero {r z p} (h : P[q]? = some (.dec r z p)) (hz : f r = 0) :
      Paso P q f z f none
  | dec {r z p} (h : P[q]? = some (.dec r z p)) (hp : 0 < f r) :
      Paso P q f p (cambia f r (f r - 1)) none
  | mudo {r j} (h : P[q]? = some (.out r j)) (hz : f r = 0) :
      Paso P q f j f none
  | out {r j} (h : P[q]? = some (.out r j)) (hp : 0 < f r) :
      Paso P q f j f (some (f r))

inductive Llega (P : Programa) : Nat → Banco → Prop where
  | inicio : Llega P 0 (fun _ => 0)
  | sigue {q f j g o} : Llega P q f → Paso P q f j g o → Llega P j g

def Produce (P : Programa) (p : Nat) : Prop :=
  ∃ q f j g, Llega P q f ∧ Paso P q f j g (some p)

/-- La clase se refiere sólo a los argumentos positivos.
    Se usa aquí la convención de enumerador finito de contadores.
    La equivalencia con otras definiciones de computabilidad es un paso aparte. -/
def CE (W : Nat → Prop) : Prop :=
  ∃ P, Admisible P ∧ ∀ p : Nat, 0 < p → (W p ↔ Produce P p)

end FJ10.Univ
