import C21Observacion
import C21Seleccion

namespace H21.Producto
open H11.Balance H2.FichasE

/-- Cada índice designa la ficha en la celda i de la numeración por filas. -/
structure Tablero (q b h : Nat) (tab : Nat → Ficha) (top : Nat → Nat) (j : Nat → Nat) : Prop where
  indice : ∀ i<b*h, j i<q
  comienzo : ∀ i<b*h, (tab (j i)).oeste=0 ↔ i%b=0
  horizontal : ∀ i<b*h, (tab (j i)).oeste=(if i=0 then 0 else (tab (j (i-1))).este)
  vertical : ∀ i<b*h, (tab (j i)).norte=(if i<b then top i else (tab (j (i-b))).sur)
  extremo : (tab (j (b*h-1))).este=0
  fondo : ∀ i<b*h, b*h≤i+b → (tab (j i)).sur=0

def autorizacion (b : Nat) (tab : Nat → Ficha) (i j : Nat) : Bool :=
  decide ((tab j).oeste=0 ↔ i%b=0)

def caraO (M : Nat) (tab : Nat → Ficha) (j : Nat) := M-(tab j).oeste
def caraE (tab : Nat → Ficha) (j : Nat) := (tab j).este
def caraN (M : Nat) (tab : Nat → Ficha) (j : Nat) := M-(tab j).norte
def caraS (tab : Nat → Ficha) (j : Nat) := (tab j).sur

structure Colores (q M : Nat) (tab : Nat → Ficha) : Prop where
  positivos : 0<q ∧ 0<M
  oeste : ∀ j<q, (tab j).oeste≤M
  este : ∀ j<q, (tab j).este≤M
  norte : ∀ j<q, (tab j).norte≤M
  sur : ∀ j<q, (tab j).sur≤M

theorem colorLimites {q M tab} (H : Colores q M tab) :
    Limites q M (caraO M tab) (caraE tab) (caraN M tab) (caraS tab) :=
  ⟨H.positivos,fun _ _ => Nat.sub_le ..,H.este,fun _ _ => Nat.sub_le ..,H.sur⟩

theorem decideUna {q b h M : Nat} (hb : 0<b) (hh : 0<h) {tab : Nat → Ficha}
    {top : Nat → Nat} (H : Colores q M tab) (g : Nat → Nat → Bool)
    (perm : ∀ i<b*h, ∀ j<q, g i j=true → autorizacion b tab i j=true)
    (obj : Objetivos (b*h) b M (caraO M tab) (caraE tab) (caraN M tab) (caraS tab)
      (fun i => tipos q (g i)) top) :
    ∃ j : Nat → Nat, Tablero q b h tab top j ∧ ∀ i<b*h, tipos q (g i)=[j i] := by
  let N := b*h
  let xs := fun i => tipos q (g i)
  have pos : 0<N := Nat.mul_pos hb hh
  have tam (i : Nat) (hi : i<N) : (xs i).length=1 := by
    have e := (obj i (by omega)).1
    simpa [ventana,hi,N,xs] using e
  let j := fun i => (xs i).headD 0
  have singleton (i : Nat) (hi : i<N) : xs i=[j i] := by
    have hi' := tam i hi
    dsimp [j]
    cases a : xs i with
    | nil => simp [a] at hi'
    | cons t ts => simp [a] at hi'; simp [hi']
  have mem (i : Nat) (hi : i<N) : j i∈xs i := by rw [singleton i hi]; simp
  have id (i : Nat) (hi : i<N) : j i<q := (indTipos q (g i)).color _ (mem i hi)
  have begin_ (i : Nat) (hi : i<N) : (tab (j i)).oeste=0 ↔ i%b=0 := by
    exact of_decide_eq_true (perm i hi _ (id i hi) (List.mem_filter.mp (mem i hi)).2)
  have vs (a i : Nat) : ventana a N xs i=
      (if a≤i ∧ i<a+N then [j (i-a)] else []) := by
    unfold ventana; split
    · rename_i hh; rw [singleton _ (by omega)]
    · rfl
  have horiz (i : Nat) (hi : i<N) : (tab (j i)).oeste=
      (if i=0 then 0 else (tab (j (i-1))).este) := by
    have e := (obj i (by omega)).2.1
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana 1 N xs i)).sum=_ at e
    rw [vs,vs] at e
    have cap := H.oeste _ (id i hi)
    by_cases ze : i=0
    · subst i; simp [pos,N, caraO] at e; simp; omega
    · have aa : 1≤i ∧ i<1+N := by omega
      simp [N,hi,aa,ze,caraE,caraO] at e ⊢; omega
  have vert (i : Nat) (hi : i<N) : (tab (j i)).norte=
      (if i<b then top i else (tab (j (i-b))).sur) := by
    have e := (obj i (by omega)).2.2
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana b N xs i)).sum+
      ventana 0 b top i=_ at e
    rw [vs,vs] at e
    have cap := H.norte _ (id i hi)
    by_cases ht : i<b
    · have aa : ¬(b≤i ∧ i<b+N) := by omega
      simp [N,hi,aa,ht,caraN,ventana] at e ⊢; omega
    · have aa : b≤i ∧ i<b+N := by omega
      simp [N,hi,aa,ht,caraN,caraS,ventana] at e ⊢; omega
  refine ⟨j,⟨id,begin_,horiz,vert,?_,?_⟩,singleton⟩
  · have e := (obj N (by omega)).2.1
    change (List.map _ (ventana 0 N xs N)).sum+(List.map _ (ventana 1 N xs N)).sum=_ at e
    rw [vs,vs] at e
    have hh : 1≤N := pos
    simpa [N,hh,caraE] using e
  · intro k hk hf
    have e := (obj (k+b) (by omega)).2.2
    change (List.map _ (ventana 0 N xs (k+b))).sum+(List.map _ (ventana b N xs (k+b))).sum+_= _ at e
    rw [vs,vs] at e
    have a : ¬k+b<N := by omega
    have v : b≤k+b ∧ k+b<b+N := by omega
    simpa [N,a,v,ventana,caraS,show ¬k+b<b by omega] using e

theorem objetivosTablero {q b h M : Nat} (hb : 0<b) (hh : 0<h) {tab : Nat → Ficha}
    {top j : Nat → Nat} (H : Colores q M tab) (board : Tablero q b h tab top j) :
    Objetivos (b*h) b M (caraO M tab) (caraE tab) (caraN M tab) (caraS tab)
      (fun i => [j i]) top := by
  let N := b*h
  have hN : 0<N := Nat.mul_pos hb hh
  have hNb : b≤N := by
    have h' := Nat.mul_le_mul_left b hh
    simpa [N] using h'
  change Objetivos N b M _ _ _ _ _ _
  have ld : (default : List Nat)=[] := rfl
  have nd : (default : Nat)=0 := rfl
  intro i hlim
  by_cases hi : i<N
  · have c0 := H.oeste _ (board.indice i hi)
    have c1 := H.norte _ (board.indice i hi)
    have e := board.horizontal i hi
    have n := board.vertical i hi
    have hleft : (1≤i ∧ i<1+N) ↔ i≠0 := by omega
    have hup : (b≤i ∧ i<b+N) ↔ ¬i<b := by omega
    change _ ∧ _ ∧ _
    constructor
    · simp [ventana,hi]
    constructor
    · by_cases z : i=0
      · subst i; simp [ventana,hN,ld,caraO,caraE] at e ⊢; omega
      · simp [ventana,hi,hleft,z,ld,caraO,caraE] at e ⊢; omega
    · by_cases t : i<b <;> simp [ventana,hi,hup,t,ld,nd,caraN,caraS] at n ⊢ <;> omega
  · have hup : b≤i ∧ i<b+N := by omega
    have last := board.fondo (i-b) (by omega) (by omega)
    have topOff : ¬i<b := by omega
    constructor
    · simp [ventana,hi,ld]
    constructor
    · by_cases z : i=N
      · subst i; have end_ := board.extremo
        change (tab (j (N-1))).este=0 at end_
        simp [ventana,show 1≤N by omega,ld,caraE,end_]
      · have out : ¬(1≤i ∧ i<1+N) := by omega
        simp [ventana,hi,out,ld]
    · simp [ventana,hi,hup,topOff,caraS,last,ld,nd]

end H21.Producto
