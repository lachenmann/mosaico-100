import MaquinaBanco
import InterpreteAcceso

namespace H12.Maquina
open H100.Interprete H100.InterpreteMemoria

def pilaMem (s : Registros) (m v : Nat) : Registros := {s with r3:=0,r4:=0,r5:=0,r32:=v,r39:=m}
def pilaPre (s : Registros) (m v : Nat) : Registros := {s with r3:=0,r4:=0,r5:=0,r32:=v,r36:=m}

private theorem encajaMem (s : Registros) (m v : Nat) :
    H100.InterpretePilas.banco .mem (banco s) m v 0 0 0=banco (pilaMem s m v) := by
  funext i; separaRegistro i
private theorem encajaPre (s : Registros) (m v : Nat) :
    H100.InterpretePilas.banco .prefijo (banco s) m v 0 0 0=banco (pilaPre s m v) := by
  funext i; separaRegistro i

theorem meteMem (s : Registros) (m v : Nat) :
    R 155 (pilaMem s m v) 168 (pilaMem s (mete v m) 0) := by
  simpa only [encajaMem,H100.InterpretePilas.metePC,Nat.reduceAdd] using
    H100.InterpretePilas.meteLiteral .mem (banco s) m v 0 0

theorem sacaMem (s : Registros) (m : Nat) :
    R 171 (pilaMem s m 0) 181 (pilaMem s (saca m).2 (saca m).1) := by
  simpa only [encajaMem,H100.InterpretePilas.sacaPC,Nat.reduceAdd,Nat.zero_add] using
    H100.InterpretePilas.sacaLiteral .mem (banco s) m 0 0

theorem sacaPre (s : Registros) (m : Nat) :
    R 199 (pilaPre s m 0) 209 (pilaPre s (saca m).2 (saca m).1) := by
  simpa only [encajaPre,H100.InterpretePilas.sacaPC,Nat.reduceAdd,Nat.zero_add] using
    H100.InterpretePilas.sacaLiteral .prefijo (banco s) m 0 0

def restaura (s : Registros) (m pre v : Nat) : Registros :=
  {s with r3:=0,r4:=0,r5:=0,r32:=v,r35:=0,r36:=pre,r37:=0,r38:=0,r39:=m}

private theorem vuelta117 (s : Registros) (m p : Nat) (hp : 0<p) :
    R 117 (restaura s m p 0) 117 (restaura s (mete (saca p).1 m) (saca p).2 0) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  refine Llega.mas (Paso.pos (v:=p) fila117 rfl) ?_
  simp only [pon36]
  avanzaI fila118
  avanzaI fila119
  apply (sacaPre {(restaura s m (p+1) 0) with r37:=1} (p+1)).trans
  refine Llega.mas (Paso.pos (v:=0) fila209 rfl) ?_
  simp only [pon37]
  avanzaI fila120
  apply (meteMem {(restaura s m (saca (p+1)).2 0) with r38:=1} m (saca (p+1)).1).trans
  refine Llega.mas (Paso.cero fila168 rfl) ?_
  refine Llega.mas (Paso.pos (v:=0) fila169 rfl) ?_
  simp only [pon38]
  exact (Paso.salta fila121).llega

theorem restaura117 (s : Registros) (m pre k : Nat) (h : Longitud pre k) :
    R 117 (restaura s m pre 0) 27 (restaura s (devuelve m pre k).1 0 0) := by
  induction k generalizing m pre with
  | zero =>
    have eq := longitudCero h
    subst pre
    exact (Paso.cero fila117 rfl).llega
  | succ k ih =>
    exact (vuelta117 s m pre (largaPos h)).trans
      (ih (mete (saca pre).1 m) (saca pre).2 (desencola h))

theorem escrituraLiteral (s : Registros) (m r v : Nat) :
    let q := baja m 0 r
    R 116 (restaura s (saca q.1).2 q.2 v) 27 (restaura s (escribe m r v) 0 0) := by
  dsimp only
  let q := baja m 0 r
  avanzaI fila116
  apply (meteMem {(restaura s (saca q.1).2 q.2 v) with r35:=1} (saca q.1).2 v).trans
  refine Llega.mas (Paso.pos (v:=0) fila168 rfl) ?_
  simp only [pon35]
  have len : Longitud q.2 r := by simpa [q] using largoBaja m 0 r 0 .vacia
  have h := restaura117 s (mete v (saca q.1).2) q.2 r len
  have val : devuelve (mete v (saca q.1).2) q.2 r = (escribe m r v,0) := restauraTrasEscritura m 0 r v
  rw [val] at h
  exact h

#print axioms escrituraLiteral
end H12.Maquina
