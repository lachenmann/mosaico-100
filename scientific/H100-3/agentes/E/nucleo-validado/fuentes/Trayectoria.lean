import Balance

namespace H11.Trayectoria
open H11.Balance

structure Arista where
  origen : Nat
  destino : Nat
  op : Op

def bit (a b : Nat) : Nat := if a=b then 1 else 0
theorem bit_iny (a b : Nat) : (∀ l, bit a l=bit b l) ↔ a=b := by
  constructor
  · intro h
    specialize h a
    by_cases he : b=a <;> simp_all [bit]
  · rintro rfl l; rfl

def llega (f : Nat → Arista) (ini : Nat) : Nat → Nat
  | 0 => ini
  | k+1 => (f k).destino

def sale (f : Nat → Arista) (n fin t : Nat) : Nat :=
  if t=n then fin else (f t).origen

theorem flujo (b n ini fin : Nat) (f : Nat → Arista) (hb : 1<b) :
    (∀ l, pack b n (fun i => bit (f i).origen l) + b^n*bit fin l =
        bit ini l + b*pack b n (fun i => bit (f i).destino l)) ↔
    ∀ i, i<n+1 → sale f n fin i = llega f ini i := by
  have chars l := control b n (bit ini l) (bit fin l)
    (fun i => bit (f i).origen l) (fun i => bit (f i).destino l) hb
    (by simp [bit]; split <;> decide) (by simp [bit]; split <;> decide)
    (fun i _ => by constructor <;> unfold bit <;> split <;> decide)
  have out (l i : Nat) : ultimo n (fun k => bit (f k).origen l) (bit fin l) i =
      bit (sale f n fin i) l := by
    by_cases hi : i=n <;> simp [ultimo,sale,hi]
  constructor
  · intro h i hi
    apply (bit_iny ..).1
    intro l
    cases i with
    | zero => simpa only [out,llega] using (chars l).1 (h l) 0 hi
    | succ j => simpa only [out,llega] using (chars l).1 (h l) (j+1) hi
  · intro h l
    apply (chars l).2
    intro i hi
    rw [out,h i hi]
    cases i <;> rfl

theorem flagPequena (op : Op) (r : Nat) : aumentar op r≤1 ∧ disminuir op r≤1 := by
  cases op with
  | salto => simp [aumentar,disminuir]
  | cero j => simp [aumentar,disminuir]
  | inc j => by_cases e : r=j <;> simp [aumentar,disminuir,e]
  | dec j => by_cases e : r=j <;> simp [aumentar,disminuir,e]

-- x t r es el dígito del registro r a tiempo t; f t es la única arista
-- seleccionada, todavía sin presuponer que estas aristas encadenen.
def Ejecucion (f : Nat → Arista) (n ini fin : Nat) (I : Nat → Nat)
    (x : Nat → Nat → Nat) : Prop :=
  (∀ i, i<n+1 → sale f n fin i=llega f ini i) ∧ x 0=I ∧
  ∀ i, i<n → paso (f i).op (x i) (x (i+1))

theorem camino (H n ini fin : Nat) (I : Nat → Nat) (x : Nat → Nat → Nat)
    (f : Nat → Arista) (hH : 0<H) (hI : ∀ r, I r<2*H)
    (hx : ∀ i r, i<n+1 → x i r<H) :
    ((∀ l, pack (2*H) n (fun i => bit (f i).origen l) + (2*H)^n*bit fin l =
        bit ini l+(2*H)*pack (2*H) n (fun i => bit (f i).destino l)) ∧
     (∀ r, pack (2*H) (n+1) (fun t => x t r) +
         (2*H)*pack (2*H) n (fun t => disminuir (f t).op r) =
       I r+(2*H)*(pack (2*H) n (fun t => x t r) +
         pack (2*H) n (fun t => aumentar (f t).op r))) ∧
     ∀ i, i<n → guarda (f i).op (x i)) ↔ Ejecucion f n ini fin I x := by
  have ctl := flujo (2*H) n ini fin f (by omega)
  have balances r := registro H n (I r) (fun t => x t r)
    (fun t => aumentar (f t).op r) (fun t => disminuir (f t).op r)
    hH (hI r) (fun i hi => hx i r hi) (fun i _ => flagPequena (f i).op r)
  constructor
  · rintro ⟨hc,hr,hg⟩
    refine ⟨ctl.1 hc,funext (fun r => ((balances r).1 (hr r)).1),?_⟩
    intro i hi
    exact (semanticaDeArista ..).1 ⟨hg i hi,fun r => ((balances r).1 (hr r)).2 i hi⟩
  · rintro ⟨hc,hi,hs⟩
    refine ⟨ctl.2 hc,?_,fun i lt => ((semanticaDeArista ..).2 (hs i lt)).1⟩
    intro r
    exact (balances r).2 ⟨congrFun hi r,
      fun i lt => ((semanticaDeArista ..).2 (hs i lt)).2 r⟩

#print axioms camino
end H11.Trayectoria
