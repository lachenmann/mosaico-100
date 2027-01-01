import Paredes26
import Tramos26
namespace E26.Cotas
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section

open E26.Plan E26.Pared E26.Tramos E26.Telescopio

def W (p : Banco A Q) := ancho (X p) (Y p) (Z p)

theorem sitio {j : Nat} (hp : 0<j) (hf : j≤22020096) :
    1≤filaDe j ∧ filaDe j≤42 ∧ centro (filaDe j)-j≤524287 ∧ j≤centro (filaDe j) := by
  unfold filaDe centro
  omega

theorem celdas (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757)
    {r j : Nat} (hr : 1≤r) (hs : r≤42) (hj : j≤524287) :
    W p (centro r-j)≤E26.Pared.cota r j := by
  have h0 : centro r-j ≠ 0 := by unfold centro;omega
  have h1 : centro r-j ≠ 22544384 := by unfold centro;omega
  unfold W ancho X Y Z
  rw [recupera hr hs hj,recupera hr hs hj,recupera hr hs hj]
  simp only [pulso,ite_eq_right h0,ite_eq_right h1,Nat.add_zero]
  exact evaluaFila hd hn hl r j hr hj

theorem fin {j : Nat} (t : Trio → Linea) (hj : 22020097≤j) : armaCol p t j=0 := by
  rw [armaCol,ite_eq_right (by omega)]

theorem exterior (p : Banco A Q) (j : Nat) (hj : 22020097≤j) : W p j≤1 := by
  unfold W ancho X Y Z
  rw [fin _ hj,fin _ hj,fin _ hj,pulso,pulso,ite_eq_right (by omega : j≠0)]
  split <;> decide

theorem cero (p : Banco A Q) : W p 0=65537 := by
  simp [W,ancho,X,Y,Z,armaCol,pulso]

theorem borde (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757) : Borde (W p) := by
  refine ⟨Nat.le_of_eq (cero p),celdas hd hn hl (r:=1) (j:=0) (by decide) (by decide) (by decide),?_⟩
  intro j h0 h1
  by_cases hf : j≤22020096
  · obtain ⟨hr,hs,hj,hg⟩ := sitio (by omega) hf
    have hc := celdas hd hn hl hr hs hj
    rw [show centro (filaDe j)-(centro (filaDe j)-j)=j by omega] at hc
    apply Nat.le_trans hc
    have he : filaDe j=1 → centro (filaDe j)-j≠0 := by unfold centro at *;omega
    unfold E26.Pared.cota
    repeat' first | omega | split
  · exact Nat.le_trans (exterior p _ (by omega)) (by decide)

theorem perfil (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757) : Perfil (W p) := by
  have h := borde hd hn hl
  constructor
  · exact h
  · intro r hr hs ht j h0 hj
    apply Nat.le_trans (celdas hd hn hl hr (by omega) hj)
    unfold E26.Pared.cota
    rw [ite_eq_right ht,ite_eq_left hs]
    split <;> rw [ite_eq_right (by omega)] <;> decide
  · intro j h0 hj
    have hg := celdas hd hn hl (r:=2) (by decide) (by decide) hj
    simp [E26.Pared.cota,show j≠0 by omega] at hg
    exact hg
  · intro r hr hs ht
    by_cases he : r=1
    · rw [he]
      exact h.1
    exact Nat.le_trans (h.2.2 _ (by unfold centro;omega) (by unfold centro;omega)) (by decide)
  · intro r hr hs
    have hg := celdas hd hn hl (r:=r-1) (j:=0) (by omega) (by omega) (by decide)
    rw [show centro (r-1)-0=centro r-524288 by unfold centro;omega] at hg
    apply Nat.le_trans hg
    simp only [E26.Pared.cota,ite_eq_right (show r-1≠1 by omega),ite_eq_right (show r-1≠2 by omega),ite_true]
    split <;> decide
  · intro r hr hs j h0 hj
    have hg := celdas hd hn hl (by omega : 1≤r) hs hj
    simpa only [E26.Pared.cota,ite_eq_right (show r≠1 by omega),
      ite_eq_right (show r≠2 by omega),ite_eq_right (show ¬r≤4 by omega),
      ite_eq_right (show j≠0 by omega)] using hg

theorem limita (h : Borde (W p)) (j : Nat) : W p j < radix := by
  by_cases a : j=0
  · rw [a,cero];decide
  by_cases b : j=524288
  · rw [b];exact Nat.lt_of_le_of_lt h.2.1 (by decide)
  exact Nat.lt_of_le_of_lt (h.2.2 j a b) (by decide)

theorem columnas (hd : 8≤D p) (hn : p.n=524287) (hl : p.L.length=277757) :
    Col 22020097 (X p) ∧ Col 22020097 (Y p) ∧ Col 22020097 (Z p) ∧
    Proteccion (X p) (Y p) (Z p) 22544384 524287 := by
  have H := perfil hd hn hl
  have u (j : Nat) := limita H.borde j
  unfold W ancho at u
  refine ⟨⟨⟨rfl,?_⟩,fun _ hj => fin _ hj⟩,⟨⟨rfl,?_⟩,fun _ hj => fin _ hj⟩,
    ⟨⟨rfl,?_⟩,fun _ hj => fin _ hj⟩,protege H⟩ <;> intro j <;> have := u j <;> omega

#print axioms celdas
#print axioms borde
#print axioms perfil
#print axioms columnas
end
end E26.Cotas
