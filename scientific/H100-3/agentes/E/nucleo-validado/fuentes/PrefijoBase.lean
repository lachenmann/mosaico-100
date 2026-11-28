import PrefijoRef
import Aristas
import REGSublistas
import PrefijoHorner

namespace H12.Prefijo
open H100.Circuito
open Termino
open H12.Aristas (ids arista)

abbrev add := Termino.op .add
abbrev sub := Termino.op .sub
abbrev mul := Termino.op .mul
abbrev cero := hilo 595
abbrev uno := hilo 596
abbrev dos := hilo 597
abbrev base := mul dos (hilo 2)
abbrev N := hilo 3
abbrev T := hilo 4
abbrev R := hilo 5
abbrev K := sub R T
abbrev prohibido := sub (sub N uno) K
def mascara (i : Nat) := sub (hilo (7+i)) uno
def registro (r k : Nat) := hilo (322+5*r+k)
def dato (r k : Nat) := sub (registro r k) uno
def sumaM (l : List Nat) := (l.map mascara).foldl add cero
def desde (l : Nat) := ids.filter (fun j => (arista j).origen == l)
def hacia (l : Nat) := ids.filter (fun j => (arista j).destino == l)
def incrementos (r : Nat) := ids.filter (fun j => H11.Balance.aumentar (arista j).op r == 1)
def decrementos (r : Nat) := ids.filter (fun j => H11.Balance.disminuir (arista j).op r == 1)
def ceros (r : Nat) := ids.filter (fun j => H11.REGSublistas.ramaCero (arista j).op r)
def inicial (r : Nat) := if r=0 then hilo 0 else if r=1 then hilo 1 else cero

def control (l : Nat) : Termino × Termino :=
  (add (sumaM (desde l)) (if l=211 then T else cero),
   add (mul base (sumaM (hacia l))) (if l=0 then uno else cero))

def filaRegistro (r k : Nat) : Termino × Termino :=
  match k with
  | 0 => (dato r 0, add (dato r 1) (mul T (dato r 2)))
  | 1 => (sub T (dato r 1),registro r 3)
  | 2 => (sub N (dato r 0),registro r 4)
  | _ => (add (dato r 0) (mul base (sumaM (decrementos r))),
          add (inicial r) (mul base (add (dato r 1) (sumaM (incrementos r)))))

def cuadradas (v : Termino) : Nat → Termino
  | 0 => v
  | j+1 => let u := cuadradas v j; mul u u
def potencia315 := ([0,1,3,4,5,8].map (cuadradas N)).foldl mul uno

def extremosPrefijo (i : Nat) : Termino × Termino :=
  if i = 0 then (N,mul base T)
  else if i = 1 then (mul R (sub base uno),sub N uno)
  else if i = 2 then (sub base (add (add (hilo 598) (hilo 0)) (hilo 1)), hilo 6)
  else if i = 3 then (sumaM ids,K)
  else if i < 217 then control (i-4)
  else if i < 377 then filaRegistro ((i-217)/4) ((i-217)%4)
  else (mul (sub N uno) (hilo 522),sub potencia315 uno)

def letrasIzq : List Termino := ids.map mascara ++
  (List.range 40).flatMap (fun r => [dato r 0,dato r 0])
def mascarasRegistro : List Termino := (List.range 40).flatMap (fun r =>
  [mul (hilo 2) R, mul (sub base uno) (sumaM (ceros r))])
def horner (v : Termino) (xs : List Termino) := xs.foldl (fun a x => add (mul a N) x) v
def puertoL := horner cero letrasIzq
def puertoP := horner (mul prohibido (hilo 522)) mascarasRegistro

noncomputable def compara (i : Nat) :=
  let (a,b) := extremosPrefijo i
  let (u,v) := salidasJSON.leer i
  decide (a.ref = some u ∧ b.ref = some v)

def CumplePrefijo (σ : String → Int) : Prop :=
  ∀ i < 378, (extremosPrefijo i).1.eval σ = (extremosPrefijo i).2.eval σ

noncomputable abbrev V (σ : String → Int) (i : Nat) := valor json σ i
def HojasPositivas (σ : String → Int) := ∀ i, 2 ≤ i → i < 523 → 0 < V σ i
noncomputable def m (σ : String → Int) (i : Nat) := V σ (7+i)-1
noncomputable def x (σ : String → Int) (r k : Nat) := V σ (322+5*r+k)-1
noncomputable def total (σ : String → Int) (js : List Nat) := (js.map (m σ)).sum
noncomputable def b (σ : String → Int) := 2*V σ 2
noncomputable def entrada (σ : String → Int) (r : Nat) :=
  if r=0 then V σ 0 else if r=1 then V σ 1 else 0
noncomputable def fprohib (σ : String → Int) := (V σ 3-1) - (V σ 5-V σ 4)
noncomputable def secI (σ : String → Int) :=
  ids.map (m σ) ++ (List.range 40).flatMap (fun r => [x σ r 0,x σ r 0])
noncomputable def secD (σ : String → Int) := (List.range 40).flatMap (fun r =>
  [V σ 2*V σ 5,(b σ-1)*total σ (ceros r)])

structure Perfil (σ : String → Int) : Prop where
  producto : V σ 3 = b σ * V σ 4
  rectangulo : V σ 5 * (b σ-1) = V σ 3-1
  ancho : b σ - ((315 + V σ 0) + V σ 1) = V σ 6
  particion : total σ ids = V σ 5-V σ 4
  etiquetas : ∀ l < 213, total σ (desde l) + (if l=211 then V σ 4 else 0) =
    b σ * total σ (hacia l) + (if l=0 then 1 else 0)
  corte : ∀ r < 40, x σ r 0 = x σ r 1 + V σ 4*x σ r 2
  cotaV : ∀ r < 40, V σ 4-x σ r 1 = V σ (322+5*r+3)
  cotaX : ∀ r < 40, V σ 3-x σ r 0 = V σ (322+5*r+4)
  actualiza : ∀ r < 40, x σ r 0+b σ*total σ (decrementos r) =
    entrada σ r + b σ*(x σ r 1+total σ (incrementos r))
  banda : (V σ 3-1)*V σ 522 = (V σ 3)^315-1

end H12.Prefijo
