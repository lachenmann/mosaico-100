import Filas104

namespace H22.Pistas.CabPre
open H22.Pistas.Campos H22.Pistas.Literal H22.Pistas.Filas
open H2.FichasE H2.Escaner H2.Operacion H2.Banco40
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def candidatos (i b : Nat) := (ramas pre[i]!).flatMap fun (m,r,dst) => comienzo m r dst b
def valida (f : Ficha) := if f.norte<433 then true else
  decide (f.oeste=124 ∧ hAnt f.este≤122 ∧
    (hAnt f.este,vAnt f.sur)∈candidatos ((f.norte-433)/2) ((f.norte-433)%2))
theorem todasValidas : tabla.all valida=true := by decide

theorem modoLegal (op : Op) {m r dst : Nat} (h : (m,r,dst)∈ramas op) : m<3 := by
  cases op with
  | inc => simp [ramas] at h; omega
  | dec => simp [ramas] at h; rcases h with h|h <;> omega

theorem acciones (i : Fin 13) (b : Bool) {ns ys : List Nat} {fin : Nat}
    (bar : Barrido 124 ((433+2*i.val+b.toNat)::ns) ys fin)
    (non : ns≠[]) (lim : ∀ v∈ns, 3≤v ∧ v≤6) (fr : hAnt fin=0) :
    ∃ (m : Fin 3) (r dst : Nat), (m.val,r,dst) ∈ ramas pre[i.val]! ∧
      accion m r dst b (ns.map vAnt)=some (ys.map vAnt) := by
  cases bar with
  | @paso _ e _ s _ ss _ hmem cola =>
    have hg := List.all_eq_true.mp todasValidas _ hmem
    have bnd : b.toNat≤1 := by cases b <;> decide
    have z : ¬433+2*i.val+b.toNat<433 := by omega
    have div : (433+2*i.val+b.toNat-433)/2=i.val := by omega
    have md : (433+2*i.val+b.toNat-433)%2=b.toNat := by omega
    simp only [valida,z,ite_false,decide_eq_true_eq,div,md,true_and] at hg
    obtain ⟨he,sel⟩ := hg
    obtain ⟨⟨m,r,dst⟩,hr,hrama⟩ := List.mem_flatMap.mp sel
    let modo : Fin 3 := ⟨m,modoLegal _ hr⟩
    have hc : ∀ n∈ns.map vAnt, 0<n ∧ n≤4 := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
      have hz := lim _ hv
      simp only [vAnt,if_neg (show v≠0 by omega)]; omega
    have ant := filaAntigua cola (fun x hx => ⟨(lim x hx).1,by have := (lim x hx).2; omega⟩) fr
    have hn : ns.map vAnt≠[] := by simpa using non
    have pos : 0<hAnt e := by
      by_cases pos : 0<hAnt e
      · exact pos
      · rw [show hAnt e=0 by omega] at ant
        cases en : ns.map vAnt with
        | nil => exact False.elim (hn en)
        | cons a ls =>
            have c := (hc a (by rw [en]; simp)).2
            rw [en] at ant
            exact False.elim (noInteriorCero c ant)
    have scan := (fisicoEscaner _ _ _ ⟨pos,he⟩ hn hc).mp ant
    exact ⟨modo,r,dst,hr,(ramaAccion modo r dst b _ _).mp ⟨_,_,_,pos,hrama,scan,rfl⟩⟩

private theorem limiteC (i : Fin 13) (b : Bool) :
    (candidatos i b.toNat).all (fun z => decide (z.1≤122 ∧ 0<z.2))=true := by decide +revert

theorem realiza (i : Fin 13) (b : Bool) {ns ys : List Nat} (non : ns≠[])
    (lim : ∀ v∈ns, 0<v ∧ v≤4) (posit : ∀ u∈ys, 0<u)
    (m : Fin 3) (r dst : Nat) (rama : (m.val,r,dst)∈ramas pre[i.val]!)
    (act : accion m r dst b ns=some ys) :
    Barrido 124 ((433+2*i.val+b.toNat)::ns.map vNuevo) (ys.map vNuevo) 124 := by
  obtain ⟨e,s,ss,he,cs,esc,rfl⟩ := (ramaAccion m r dst b ns ys).mpr act
  have existe : (e,s)∈candidatos i b.toNat := List.mem_flatMap.mpr ⟨_,rama,cs⟩
  have cap : e≤122 ∧ 0<s := of_decide_eq_true (List.all_eq_true.mp (limiteC i b) _ existe)
  have fis := (fisicoEscaner ns ss e ⟨he,cap.1⟩ non lim).mpr esc
  have acepta : levanta ⟨0,e,5+2*(213+i.val)+b.toNat,s⟩∈cabezas := by
    apply List.mem_flatMap.mpr
    refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨(m.val,r,dst),rama,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨b.toNat,by cases b <;> simp,List.mem_map.mpr ⟨(e,s),cs,rfl⟩⟩
  have t := (H22.Pistas.Literal.corresponde _).mpr (Or.inr (Or.inl acepta))
  have hs : 5+2*(213+i.val)+b.toNat+2=433+2*i.val+b.toNat := by omega
  have nk : 5+2*(213+i.val)+b.toNat≠0 := by omega
  change Barrido 124 _ (vNuevo s::ss.map vNuevo) 124
  apply Barrido.paso (e:=hNuevo e)
  · simpa [hNuevo,vNuevo,levanta,Nat.ne_of_gt he,Nat.ne_of_gt cap.2,hs,nk] using t
  · exact extiendeNormal fis (fun v hv => posit v (by simp [hv]))

#print axioms acciones
#print axioms realiza
end H22.Pistas.CabPre
