import Filas24
namespace E24.Control
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Forma E24.Filas
variable {A Q : Type}

structure Datos (p : Banco A Q) (k : Nat) : Prop where
  hd : 8≤D p
  hn : p.n=524287
  hk : p.n=k+1
  hueco : p.L.length<k

def habil (p : Banco A Q) (i : Nat) : Prop := ∃ t, p.L[i]?=some t ∧ t.2.1≠.cero
def unica (j i : Nat) := if i=j then 1 else 0
def valida (p : Banco A Q) (k x : Nat) : Prop :=
  forma (D p) p.n x ∧
  ∀ j<k, ¬habil p j → marca (D p) k x (unica j)=0
variable {p : Banco A Q} {k i x : Nat}

theorem habil_lt (h : Datos p k) (hi : habil p i) : i < k := by
  obtain ⟨t,e,_⟩ := hi
  have hl : i<p.L.length := by
    apply Classical.byContradiction
    intro nh
    have bad := Nat.le_of_not_lt nh
    rw [List.getElem?_eq_none bad] at e
    contradiction
  exact Nat.lt_trans hl h.hueco

theorem sumaUnica {j : Nat} (hj : j<k) : total k (unica j)=1 := by
  induction k generalizing j with
  | zero => omega
  | succ n ih =>
    rw [total]
    cases j with
    | zero =>
      have hz (t : Nat) : total t (fun _ => 0) = 0 := by
        induction t with
        | zero => rfl
        | succ t ht => rw [Filas.agrega,ht]
      rw [show sig (unica 0)=(fun _ => 0) by funext i;simp [sig,unica],hz]
      rfl
    | succ j =>
      rw [show sig (unica (j+1))=unica j by funext i;simp [sig,unica],ih (by omega)]
      simp [unica]

theorem coincide (h : Datos p k) (hx : parte (K (D p) p.n) x) :
    valida p k x ↔ (codigo p).valida x := by
  constructor
  · intro ⟨hf,ht⟩
    rcases (pasa (D:=D p) (a:=p.a) rfl h.hd h.hn hx).mp hf with rfl|⟨b,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨_,.cero⟩
    · exact ⟨_,.sem b⟩
    have hn := h.hk
    by_cases hit : i<k
    · by_cases ha : habil p i
      · obtain ⟨t,he,ht⟩ := ha
        exact ⟨t,.ord hi he ht⟩
      have g := ht i hit ha
      rw [hn,antes (D:=D p) (a:=p.a) rfl h.hd hit] at g
      simp [unica] at g
    · have ej : i=k := by omega
      subst i
      obtain ⟨j,hj,hj'⟩ : ∃ j<k, ¬habil p j := by
        refine ⟨p.L.length,h.hueco,?_⟩
        rintro ⟨t,e,_⟩
        simp at e
      have g := ht j hj hj'
      rw [hn,seleccion (D:=D p) (a:=p.a) rfl h.hd (Nat.lt_succ_self _),equil,
          ite_eq_left rfl,sumaUnica hj] at g
      contradiction
  · intro hv
    refine ⟨Forma.valida h.hd h.hn hv,?_⟩
    obtain ⟨t,hx⟩ := hv
    intro j hj hbad
    cases hx with
    | cero => exact Filas.vacia _ _ _
    | sem b =>
      rw [h.hk]
      exact Filas.origen h.hd _ _ _
    | @ord i t hi he ht =>
      have ha : habil p i := ⟨_,he,ht⟩
      have hne : i≠j := fun e => hbad (e ▸ ha)
      rw [h.hk,antes (D:=D p) (a:=p.a) rfl h.hd (habil_lt h ha)]
      simp [unica,hne]

#print axioms sumaUnica
#print axioms coincide
end E24.Control
