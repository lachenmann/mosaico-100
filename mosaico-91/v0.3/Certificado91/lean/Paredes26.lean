import Plan26
namespace E26.Pared
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section

open E26.Plan

theorem hueco {i : Nat} (hd : 8≤D p) (hi : i<p.n) (hm : p.L.length≤i) :
    E23.Fiel.lee p (ord (D p) p.n i)=E23.Fiel.vacia := by
  obtain ⟨_,_,e,g⟩ := ficha hd (a:=p.a) rfl hi
  have k : 8≤D p^(i+1) :=
    Nat.le_trans hd (by rw [Nat.pow_succ];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  simp only [E23.Fiel.lee,ite_eq_right (Nat.ne_of_gt g),e,ite_eq_right (show D p^(i+1)≠2 by omega),
    ite_eq_right (show D p^(i+1)≠4 by omega)]
  rw [indice (D:=D p) (a:=p.a) rfl hd i,List.getElem?_eq_none hm]
  rfl

theorem baja (p : Banco A Q) (g : Nat → Nat) : bajo p g ≤12 := (E24.Color.tabla _ _).1

theorem acota (f : Nat → Nat) (i : Nat) (hi : f i≤1) : equil 524286 f i≤1 := by
  rw [equil];split <;> omega

theorem digital (p : Banco A Q) (g : Nat → Nat) (i : Nat) :
    equil 524286 (peso p g) i≤1 := acota _ _ (by unfold peso; omega)

theorem colorNulo {T : Type} {i : Nat} (hd : 8≤D p) (hi : i<p.n) (hm : p.L.length≤i)
    (ht : i<524286) (f : E17.Fichas.Pieza A Q → T) (l : List T) (k : Nat) :
    equil 524286 (peso p (tag (f E23.Fiel.vacia::l) k ∘ (fun u => f (E23.Fiel.lee p u)))) i=0 := by
  rw [equil,ite_eq_right (by omega),peso,Function.comp_apply,hueco hd hi hm,neutro]

def cota (r j : Nat) :=
  if r=1 then (if j=0 then 4194307 else 8)
  else if r=2 then (if j=0 then 7 else 0)
  else if r≤4 then (if j=0 then 0 else 8)
  else if j=0 then 12
  else if j≤277757 ∨ j=524287 then 16 else 0

def costo (t : Trio) (j : Nat) :=
  leeLinea t.a j + leeLinea t.b j + leeLinea t.c j


def limite (j : Nat) := if j=0 then 12 else if j≤277757 ∨ j=524287 then 16 else 0

structure Escala (f : Nat → Nat) : Prop where
  uno : ∀ i, f i≤1
  nulo : ∀ i, 277757≤i → i<524286 → f i=0

theorem escala {T : Type} (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757)
    (f : E17.Fichas.Pieza A Q → T) (l : List T) (k : Nat) :
    Escala (equil 524286 (peso p (tag (f E23.Fiel.vacia::l) k ∘ (fun u => f (E23.Fiel.lee p u))))) := by
  refine ⟨digital _ _,?_⟩
  intro i hi he
  exact colorNulo hd (by omega) (by omega) he f l k

theorem parL {f g : Nat → Nat} {b : Nat} (hf : Escala f) (hg : Escala g)
    (hb : b≤12) (j : Nat) (hj : j≤524287) :
    costo ⟨⟨0,f⟩,⟨b,g⟩,nula⟩ j ≤ limite j ∧
    costo ⟨⟨0,f⟩,nula,⟨b,g⟩⟩ j ≤ limite j := by
  by_cases he : j=0
  · simp [he,costo,leeLinea,nula,limite,hb]
  simp only [costo,nula,leeLinea,limite,ite_eq_right he,Nat.mul_zero,Nat.add_zero]
  split
  · have := hf.uno (j-1)
    have := hg.uno (j-1)
    omega
  · rw [hf.nulo (j-1) (by omega) (by omega),hg.nulo (j-1) (by omega) (by omega)]
    omega

theorem direcciones (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757)
    (i j : Nat) (hj : j≤524287) :
    costo (h p i) j ≤ limite j ∧ costo (v p i) j ≤ limite j := by
  have d1 := escala hd hn hl (fun t => t.1) (p.L.map (fun t => t.1)) i
  have d2 := escala hd hn hl (fun t => t.2.2.1) (p.L.map (fun t => t.1)) i
  have d3 := escala hd hn hl (fun t => t.2.1) (p.L.map (fun t => t.2.1)) i
  have d4 := escala hd hn hl (fun t => t.2.2.2) (p.L.map (fun t => t.2.1)) i
  have b1 := baja p (tag (horizontal p) i ∘ (codigo p).e)
  have b2 := baja p (tag (vertical p) i ∘ (codigo p).s)
  exact ⟨(parL d1 d2 b1 j hj).1,(parL d3 d4 b2 j hj).2⟩

theorem inicio {f g : Nat → Nat} (hm : ∀ i, f i≤1) (hu : ∀ i, g i≤1) (j : Nat) :
    costo ⟨⟨4194307,fun _ => 1⟩,nula,nula⟩ j ≤ cota 1 j ∧
    costo ⟨⟨7,fun _ => 0⟩,nula,nula⟩ j ≤ cota 2 j ∧
    costo ⟨⟨0,f⟩,nula,nula⟩ j ≤ cota 3 j ∧
    costo ⟨⟨0,g⟩,nula,nula⟩ j ≤ cota 4 j := by
  have hm' := hm (j-1)
  have hu' := hu (j-1)
  by_cases he : j=0 <;> simp [costo,cota,leeLinea,nula,he] <;> omega

theorem evaluaFila (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757)
    (r j : Nat) (hr : 1≤r) (hj : j≤524287) : costo (fila p r) j ≤ cota r j := by
  have dm (i : Nat) : equil 524286 (mal p) i≤1 := acota _ _ (by unfold mal;split <;> decide)
  have du (i : Nat) : equil 524286 (unica p.L.length) i≤1 := acota _ _ (by unfold unica;split <;> decide)
  obtain ⟨h1,h2,h3,h4⟩ := inicio dm du j
  by_cases hr4 : r≤4
  · have e : r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · simp only [fila,cota,ite_eq_right hr4,ite_eq_right (show r≠1 by omega),ite_eq_right (show r≠2 by omega),
      ite_eq_right (show r≠3 by omega),ite_eq_right (show r≠4 by omega)]
    by_cases hq : r<24
    · rw [ite_eq_left hq];exact (direcciones hd hn hl (r-5) j hj).1
    · rw [ite_eq_right hq];exact (direcciones hd hn hl (r-24) j hj).2

#print axioms hueco
#print axioms colorNulo
#print axioms direcciones
#print axioms evaluaFila
end
end E26.Pared
