import CabPre104
import Anchos104

namespace H22.Pistas.Sem
open H22.Pistas.Literal H22.Pistas.Filas
open H21.Fichas (Efecto)

def banco4 (s : Estado) : H100.Interprete.Banco
  | 0 => s.x | 1 => s.k | 2 => s.o | 3 => s.t | _ => 0

def asigna (s : Estado) (r v dst : Nat) : Estado :=
  ⟨dst,if r=0 then v else s.x,if r=1 then v else s.k,
    if r=2 then v else s.o,if r=3 then v else s.t⟩

theorem bancoAsigna {s : Estado} {r v dst : Nat} (hr : r<4) :
    banco4 (asigna s r v dst)=H100.Interprete.pon (banco4 s) r v := by
  funext i
  have c : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases c with rfl|rfl|rfl|rfl <;>
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i <;> rfl

def ejecuta (s : Estado) : Op → Estado
  | .inc r j => asigna s r (banco4 s r+1) j
  | .dec r z j => match banco4 s r with
    | 0 => asigna s r 0 z
    | n+1 => asigna s r n j

theorem coincide (i : Fin 13) (s : Estado) (pc : s.pc=213+i.val) :
    paso s=ejecuta s pre[i.val]! := by
  obtain ⟨x,hx⟩ := i
  obtain ⟨p,a,b,c,d⟩ := s
  change p=213+x at pc
  subst p
  have hi : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨
      x=9 ∨ x=10 ∨ x=11 ∨ x=12 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | (cases a <;> rfl) | (cases b <;> rfl) | (cases c <;> rfl) | (cases d <;> rfl)

theorem alcance (i : Fin 13) : (ramas pre[i.val]!).all (fun t => decide (t.2.1<4 ∧ t.2.2<226))=true := by
  decide +revert

theorem especifica (s : Estado) (op : Op) {m : Fin 3} {r dst v : Nat}
    (hr : (m.val,r,dst)∈ramas op) (he : Efecto m (banco4 s r) v) :
    ejecuta s op=asigna s r v dst := by
  cases op with
  | inc r j =>
    simp only [ramas,List.mem_singleton,Prod.mk.injEq] at hr
    obtain ⟨hm,rfl,rfl⟩ := hr
    have mm : m=0 := Fin.ext hm
    subst m
    change v=banco4 s r+1 at he
    rw [he]; rfl
  | dec r z j =>
    simp only [ramas,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨hm,rfl,rfl⟩|⟨hm,rfl,rfl⟩
    · have mm : m=2 := Fin.ext hm
      subst m
      change banco4 s r=0 ∧ v=banco4 s r at he
      rw [he.2,he.1]; simp [ejecuta,he.1]
    · have mm : m=1 := Fin.ext hm
      subst m
      change banco4 s r=v+1 at he
      simp [ejecuta,he]

theorem construye (s : Estado) (op : Op) :
    ∃ (m : Fin 3) (r dst v : Nat), (m.val,r,dst)∈ramas op ∧ Efecto m (banco4 s r) v ∧
      ejecuta s op=asigna s r v dst := by
  cases op with
  | inc r j => exact ⟨0,r,j,banco4 s r+1,by simp [ramas],rfl,rfl⟩
  | dec r z j =>
    cases h : banco4 s r with
    | zero => exact ⟨2,r,z,0,by simp [ramas],⟨h,h.symm⟩,by simp [ejecuta,h]⟩
    | succ n => exact ⟨1,r,j,n,by simp [ramas],h,by simp [ejecuta,h]⟩

#print axioms coincide
#print axioms especifica
#print axioms construye
end H22.Pistas.Sem
