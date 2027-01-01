import Concreta21
import Directa21
namespace E21.Conteo
open E18.Cinta E17.Fichas E21.Dispersa
variable {S G : Type} (M : Motor S G)

theorem fija {A B : Type} (l : List A) {f : A → List B} (n : Nat)
    (h : ∀ a, (f a).length=n) : (l.flatMap f).length=l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def Total := ∀ i s g, M.instr i s g≠none
def Frontera := ∀ s g t h, M.instr true s g≠some (t,h,.izq)

theorem barrido {Γ : Type} (B : E19.Barrido.Plan S Γ) :
    Total (E19.Barrido.cinta B) ∧ Frontera (E19.Barrido.cinta B) := by
  constructor
  · intro i s g
    cases s with
    | vuelve s => cases i <;> simp [E19.Barrido.cinta]
    | busca s =>
      cases g with
      | none => simp [E19.Barrido.cinta]
      | some x => cases e : B.acto s x <;> simp [E19.Barrido.cinta,e]
  · intro s g t h
    cases s with
    | vuelve s => simp [E19.Barrido.cinta]
    | busca s =>
      cases g with
      | none => simp [E19.Barrido.cinta]
      | some x => cases e : B.acto s x <;> simp [E19.Barrido.cinta,e]

theorem cuentaB (ht : Total M) (s : S) (g : G) :
    (bloque M false s g).length=3 := by
  unfold bloque real
  cases op : M.instr false s g with
  | none => exact False.elim (ht _ _ _ op)
  | some a =>
    obtain ⟨t,h,d⟩ := a
    cases d <;> rfl

theorem cuentaA (ht : Total M) (hf : Frontera M) (l : H (K S)) (s : S) (g : G) :
    ((bloque M true s g).flatMap (arranca l)).length=2 := by
  unfold bloque real
  cases op : M.instr true s g with
  | none => exact False.elim (ht _ _ _ op)
  | some a =>
    obtain ⟨t,h,d⟩ := a
    cases d with
    | izq => exact False.elim (hf _ _ _ _ op)
    | _ => rfl

theorem primera (ht : Total M) (hf : Frontera M) (ss : List S) (gs : List G) (l : H (K S)) :
    ((aristas M ss gs true).flatMap (arranca l)).length=gs.length+ss.length*(gs.length*2) := by
  unfold aristas
  simp only [List.flatMap_append,List.length_append,List.flatMap_map,List.flatMap_assoc]
  rw [fija gs 1 (by intro; rfl),fija gs 0 (by intro;rfl)]
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  exact congrArg (gs.length+·) (fija ss _ (fun s => fija gs _ (cuentaA M ht hf l s)))

theorem resto (ht : Total M) (ss : List S) (gs : List G) :
    (aristas M ss gs false).length=gs.length+gs.length+ss.length*(gs.length*3) := by
  unfold aristas
  rw [List.length_append,List.length_append,List.length_map,List.length_map]
  exact congrArg (gs.length+gs.length+·) (fija ss _ (fun s => fija gs _ (cuentaB M ht s)))

theorem formula [DecidableEq S] [DecidableEq G] (ht : Total M) (hf : Frontera M)
    (ss : List S) (gs : List G) :
    (lista M ss gs).length =
    let n := ss.length
    let a := gs.length
    11 + 2*(a+n*(a*2)) + (a+a+n*(a*3)) + 2*(a*2) + (a+n*a)*2 := by
  have hl : (E18.Listado.letras ss gs).length=gs.length+ss.length*gs.length := by
    unfold E18.Listado.letras
    rw [List.length_append,List.length_map]
    exact congrArg (gs.length+·) (fija ss _ (fun _ => List.length_map _))
  rw [E21.Directa.sinFiltro]
  unfold posibles
  simp only [List.length_append,List.length_map,resto M ht]
  rw [fija (finales S) _ (primera M ht hf ss gs)]
  rw [fija (finales S) (gs.length*2) (fun _ => fija gs 2 (fun _ => by rw [List.length_map];rfl))]
  rw [fija (E18.Listado.letras ss gs) 2 (fun _ => by rw [List.length_map];rfl),hl]
  rfl

open E21.Concreta
theorem cantidad : fichas.length=277757 := by
  have h : Total M ∧ Frontera M := barrido _
  unfold fichas
  rw [formula M h.1 h.2 ss gs,tam.1,tam.2]

#print axioms barrido
#print axioms formula
#print axioms cantidad
end E21.Conteo
