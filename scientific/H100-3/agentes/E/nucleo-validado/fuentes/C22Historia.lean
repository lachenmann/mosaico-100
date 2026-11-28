import C22Paso
import C22Filas
import C22Techo
import A21Historia
namespace H22.Historia
open H100.Interprete H21.Fichas H21.Lineas H22.Filas H22.Prefijo H22.Grande H22.Techo
open H2.FilaE (bandas normales marcado)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem desdeFilas {m k h n : Nat} {xs : List Nat} {s : Estado} (pc : s.pc<213) (hc : Cabe k s.reg)
    (pasos : Filas h (filaGrande m k s) (n::xs)) (acc : n=427 ∨ n=428) :
    ∃ t, Llega s ⟨211,t⟩ := by
  induction h generalizing s with
  | zero =>
    have e0 {u v : List Nat} (e : Filas 0 u v) : u=v := by cases e; rfl
    have e := e0 pasos
    change (5+2*s.pc+(H21.Fichas.bloque k (s.reg 0)).1.toNat)::_=n::xs at e
    have head := (List.cons.inj e).1
    have ble : (H21.Fichas.bloque k (s.reg 0)).1.toNat≤1 := by cases (H21.Fichas.bloque k (s.reg 0)).1 <;> decide
    have hp : s.pc=211 := by rcases acc with h|h <;> omega
    obtain ⟨p,b⟩ := s; change p=211 at hp; subst p; exact ⟨b,.id _⟩
  | succ h ih =>
    cases pasos with
    | paso row tail =>
      rcases filaImplicaG pc hc row with ⟨t,st,ht,rfl⟩|⟨hp,_⟩
      · obtain ⟨u,cam⟩ := ih (pcSiguiente pc st) ht tail
        exact ⟨u,.mas st cam⟩
      · obtain ⟨p,b⟩ := s; change p=211 at hp; subst p; exact ⟨b,.id _⟩

def blanco (k : Nat) := List.replicate k 1 ++ bandas (tramo k (fun _ => 0) 1 39)

private theorem bitsCero (k : Nat) : palabra k 0=List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [palabra,ih,List.replicate_succ]

private theorem marcaCero (k : Nat) : marcado (H21.Fichas.bloque k 0)=3::List.replicate k 1 := by
  simp [marcado,H21.Fichas.bloque,normales,bitsCero]

private theorem porCeros (k a l : Nat) :
    tramo k (fun _ => 0) a l=List.replicate l (H21.Fichas.bloque k 0) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => simp [tramo,ih,List.replicate_succ]

private theorem soloCeros (k a l : Nat) (x : Nat) (mem : x∈bandas (tramo k (fun _ => 0) a l)) :
    x=1 ∨ x=3 := by
  induction l generalizing a with
  | zero => simp [tramo,bandas] at mem
  | succ l ih =>
    change x∈marcado (H21.Fichas.bloque k 0)++bandas (tramo k (fun _ => 0) (a+1) l) at mem
    rcases List.mem_append.mp mem with u|u
    · rw [marcaCero] at u
      rcases List.mem_cons.mp u with h|h
      · exact .inr h
      · exact .inl (List.mem_replicate.mp h).2
    · exact ih _ u

theorem libres (k : Nat) (x : Nat) (mem : x∈blanco k) : x=1 ∨ x=3 := by
  rcases List.mem_append.mp mem with h|h
  · exact .inl (List.mem_replicate.mp h).2
  · exact soloCeros _ _ _ _ h

theorem prolongaTecho (k m e p : Nat) :
    techo k m e p++3::blanco k=filaGrande (m+2) k ⟨0,H12.Aristas.inicial e p⟩ := by
  let b := H12.Aristas.inicial e p
  have l : m+2+39=(m+1)+40 := by omega
  have zz : tramo k b (1+(m+1)) 40=tramo k (fun _ => 0) (1+(m+1)) 40 := by
    apply congrTramo
    intro i hi _
    simp [b,H12.Aristas.inicial,show i≠0 by omega,show i≠1 by omega]
  have tail : bandas (tramo k b (1+(m+1)) 40)=3::blanco k := by
    rw [zz,porCeros]
    change marcado (H21.Fichas.bloque k 0) ++ bandas (List.replicate 39 (H21.Fichas.bloque k 0))=_
    rw [marcaCero]
    simp [blanco,porCeros]
  change ((_::_)++3::blanco k) =
    (5+2*0+(H21.Fichas.bloque k (b 0)).1.toNat)::(normales (H21.Fichas.bloque k (b 0)).2++bandas (tramo k b 1 (m+2+39)))
  rw [l,concatenaTramo k b 1 (m+1) 40]
  simp only [bandas,List.flatMap_append] at tail ⊢
  simp only [List.cons_append,List.append_assoc,tail]
  rfl

theorem delPrefijo {N b k m e p : Nat} {top f} (ancho : 1<b)
    (inicio : toma b top=techo k m e p) (he : e<2^(k+1)) (hp : p<2^(k+1))
    (P : Observado N b top f) :
    ∃ t, Llega ⟨0,H12.Aristas.inicial e p⟩ ⟨211,t⟩ := by
  obtain ⟨h,n,l,a,filas⟩ := prefijoAFilas P ancho (blanco k) (libres k)
  rw [inicio,prolongaTecho] at filas
  have cap : Cabe k (H12.Aristas.inicial e p) := by
    intro i _
    simp only [H12.Aristas.inicial]
    split
    · exact he
    · split
      · exact hp
      · exact Nat.two_pow_pos _
  exact desdeFilas (by decide : 0<213) cap filas a

theorem emite {N b k m e p : Nat} {top f} (pe : 0<e) (pp : 0<p) (ancho : 1<b)
    (inicio : toma b top=techo k m e p) (he : e<2^(k+1)) (hp : p<2^(k+1))
    (P : Observado N b top f) : H11.Fuente.Emite e p :=
  (enlaceI e p pe pp).mpr (delPrefijo ancho inicio he hp P)

#print axioms emite
end H22.Historia
