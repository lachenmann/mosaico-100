import C22Prefijo
import C22Banco
import Lineas21
namespace H22.Filas
open H22.Prefijo H22.Banco H2.FichasE H21.Lineas H21.Fichas
set_option maxHeartbeats 2500000

private theorem finToma {α : Type} (n : Nat) (f : Nat → α) :
    toma (n+1) f=toma n f++[f n] := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change f 0::toma (n+1) (fun i => f (i+1))=f 0::(toma n (fun i => f (i+1))++[f (n+1)])
    rw [ih]

theorem prefijoAFilas {N b top f} (P : Observado N b top f) (grande : 1<b)
    (zs : List Nat) (cero : ∀ t∈zs,t=1 ∨ t=3) :
    ∃ h n l, (n=427 ∨ n=428) ∧ Filas h (toma b top++3::zs) (n::l) := by
  obtain ⟨j,jn,jm,ja,prev,_⟩ := recupera P
  let h := j/b
  have div := Nat.mod_add_div j b
  have jb : j=h*b := by simpa [h,jm,Nat.mul_comm] using div.symm
  let edge := fun i => if i<b then top i else (f (i-b)).sur
  let cut := fun r => toma b (fun i => edge (r*b+i))
  have first : cut 0=toma b top := by
    apply H21.Lineas.ext
    intro i hi; simp [edge,hi]
  have full (r : Nat) (rr : r<h) : (r+1)*b≤j := by rw [jb]; exact Nat.mul_le_mul_right b rr
  have one (r : Nat) (rr : r<h) :
      Fila (cut r++3::zs) (cut (r+1)++3::zs) := by
    have fit := full r rr
    rw [Nat.succ_mul] at fit
    let F := fun i => f (r*b+i)
    let bord := fun i => if i<b then (F i).oeste else 0
    have legal (i : Nat) (ii : i<b) : F i∈literal := P.legal _ (by omega)
    have left : bord 0=0 := by
      simp only [bord,if_pos P.ancho,F,Nat.add_zero]
      exact (cabeceras P _ (by omega)).mpr (Nat.mul_mod_left r b)
    have east (i : Nat) (ii : i<b) : (F i).este=bord (i+1) := by
      have hp : r*b+(i+1)<N := by omega
      have hor := P.horizontal (r*b+(i+1)) hp
      rw [if_neg (by omega : r*b+(i+1)≠0),show r*b+(i+1)-1=r*b+i by omega] at hor
      by_cases inner : i+1<b
      · simpa [bord,inner,F] using hor.symm
      · have ie : i+1=b := by omega
        have md : (r*b+(i+1))%b=0 := by rw [ie,←Nat.succ_mul]; exact Nat.mul_mod_left _ _
        have zero_ := (cabeceras P _ hp).mpr md
        simpa [bord,inner,F] using hor.symm.trans zero_
    have row := crea b F bord legal (fun i hi => by simp [bord,hi]) east (by simp [bord])
    rw [left] at row
    have top_ : toma b (fun i => (F i).norte)=cut r := by
      apply H21.Lineas.ext
      intro i hi; exact P.vertical _ (by omega)
    have bot_ : toma b (fun i => (F i).sur)=cut (r+1) := by
      apply H21.Lineas.ext
      intro i hi
      simp only [edge,Nat.succ_mul,if_neg (by omega : ¬r*b+b+i<b),show r*b+b+i-b=r*b+i by omega,F]
    have last : b=b-1+1 := by omega
    have it : b-1<b := by omega
    have itp : 0<b-1 := by omega
    have hiN : r*b+(b-1)<N := by omega
    have md : (r*b+(b-1))%b=b-1 := by rw [Nat.mul_comm r b,Nat.mul_add_mod,Nat.mod_eq_of_lt it]
    have low : (F (b-1)).norte≤4 := by
      have c := (cabeceras P _ hiN)
      have w := (propiedades _ (legal _ it)).2.1
      dsimp [F] at w ⊢
      omega
    have pos : 0<(F (b-1)).sur := Nat.pos_of_ne_zero ((prev _ (by omega)).1)
    have ends (g : Nat → Nat) : toma b g=toma (b-1) g++[g (b-1)] := by
      conv => lhs; rw [last]
      exact finToma _ _
    have ext_ := extiende row _ _ _ _ (ends _) (ends _) low pos zs cero
    simpa only [top_,bot_] using ext_
  have hist (m r : Nat) (le : r+m≤h) : Filas m (cut r++3::zs) (cut (r+m)++3::zs) := by
    induction m generalizing r with
    | zero => exact .fin _
    | succ m ih =>
      exact .paso (one r (by omega)) (by simpa only [Nat.succ_add,Nat.add_succ] using ih (r+1) (by omega))
  have trace := hist h 0 (by omega)
  rw [Nat.zero_add,first] at trace
  have posb := P.ancho
  obtain ⟨v,vb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posb)
  have last : cut h=edge j::toma v (fun i => edge (h*b+(i+1))) := by
    unfold cut; conv => lhs; arg 1; rw [vb]
    simp [toma,jb]
  have pe : (f j).norte=edge j := P.vertical j jn
  rw [last] at trace
  exact ⟨h,edge j,_,pe ▸ ja,trace⟩

#print axioms prefijoAFilas
end H22.Filas
