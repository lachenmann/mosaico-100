import MaquinaRestauracion
import MaquinaLista

namespace H12.Maquina
open H100.Interprete H100.InterpreteMemoria H11.Fuente

def acceso (s : Registros) (m pre r v p o : Nat) : Registros :=
  {s with r1:=p,r3:=0,r4:=0,r5:=0,r12:=0,r25:=o,r26:=r,r29:=0,r30:=0,r31:=0,r32:=v,r33:=0,r34:=0,r36:=pre,r39:=m}

private theorem encaja (s : Registros) (m pre r v p o : Nat) :
    H100.InterpreteAcceso.banco (banco s) m pre r v p o 0 0 0 = banco (acceso s m pre r v p o) := by
  funext i; separaRegistro i

private theorem localiza (s : Registros) (m r p o : Nat) :
  R 85 (acceso s m 0 r 0 p o) 89 (acceso s (baja m 0 r).1 (baja m 0 r).2 0 0 p o) := by
  simpa only [encaja] using H100.InterpreteAcceso.localizaLiteral (banco s) m 0 r p o

def valorLeido (s : Registros) (m r p o : Nat) :=
  acceso s (saca (baja m 0 r).1).2 (baja m 0 r).2 0 (lee m r) p o

theorem accesoLiteral (s : Registros) (m r p o : Nat) :
    R 84 (acceso s m 0 r 0 p (o+1)) 90 (valorLeido s m r p o) := by
  refine Llega.mas (Paso.pos (v:=o) fila84 rfl) ?_
  simp only [pon25]
  apply (localiza s m r p o).trans
  avanzaI fila89
  let q := baja m 0 r
  apply (sacaMem {(acceso s q.1 q.2 0 0 p o) with r31:=1} q.1).trans
  refine Llega.mas (Paso.cero fila181 rfl) ?_
  refine Llega.mas (Paso.pos (v:=0) fila182 rfl) ?_
  simp only [pon31]
  unfold valorLeido
  rw [←apuntado m 0 r]
  exact .id _

def edicion (s : Registros) (m r v : Nat) :=
  restaura s (saca (baja m 0 r).1).2 (baja m 0 r).2 v

theorem primero (s : Registros) (m r v j : Nat) :
    R 113 (edicion {s with r11:=0,r27:=j} m r v) 27
      (restaura {s with r11:=j+1,r27:=0} (escribe m r v) 0 0) := by
  apply (mover113 (edicion s m r v) j 0).trans
  simp only [Nat.zero_add]
  avanzaI fila115
  exact escrituraLiteral {s with r11:=j+1,r27:=0} m r v

theorem segundo (s : Registros) (m r v j : Nat) :
    R 110 (edicion {s with r11:=0,r28:=j} m r v) 27
      (restaura {s with r11:=j+1,r28:=0} (escribe m r v) 0 0) := by
  apply (mover110 (edicion s m r v) j 0).trans
  simp only [Nat.zero_add]
  refine Llega.mas (Paso.salta fila112) ?_
  avanzaI fila115
  exact escrituraLiteral {s with r11:=j+1,r28:=0} m r v

def marco (p n : Nat) (xs : List Bool) (trab : Instruccion) (u v : Nat) : Registros :=
  {r1:=p,r9:=n,r10:=cinta xs,r14:=op trab,r15:=reg trab,r16:=uno trab,r17:=dos trab,r27:=u,r28:=v}

def despacho (p n : Nat) (xs : List Bool) (m : Nat) (trab i : Instruccion) :=
  listo {r1:=p,r10:=cinta xs,r39:=m} n trab (guarda i)

theorem halta (p n : Nat) (xs : List Bool) (m : Nat) (t : Instruccion) :
    Rechaza 84 (despacho p n xs m t .halt) :=
  ⟨_,(Paso.cero fila84 rfl).llega⟩

theorem avanzaInc (p n : Nat) (xs : List Bool) (m r u : Nat) (t : Instruccion) :
    R 84 (despacho p n xs m t (.inc r u)) 27
      (restaura {(marco p n xs t u 0) with r11:=u+1,r27:=0} (escribe m r (lee m r+1)) 0 0) := by
  let s := marco p n xs t u 0
  apply (accesoLiteral s m r p 0).trans
  refine Llega.mas (Paso.cero fila90 rfl) ?_
  avanzaI fila108
  exact primero s m r (lee m r+1) u

theorem avanzaDecCero (p n : Nat) (xs : List Bool) (m r u v : Nat) (t : Instruccion)
    (hz : lee m r=0) :
    R 84 (despacho p n xs m t (.dec r u v)) 27
      (restaura {(marco p n xs t u v) with r11:=u+1,r27:=0} (escribe m r 0) 0 0) := by
  let s := marco p n xs t u v
  apply (accesoLiteral s m r p 1).trans
  refine Llega.mas (Paso.pos (v:=0) fila90 rfl) ?_
  simp only [pon25]
  refine Llega.mas (Paso.cero fila91 rfl) ?_
  refine Llega.mas (Paso.cero fila109 hz) ?_
  unfold valorLeido
  rw [hz]
  exact primero s m r 0 u

theorem avanzaDecPos (p n : Nat) (xs : List Bool) (m r u v : Nat) (t : Instruccion)
    (hz : 0<lee m r) :
    R 84 (despacho p n xs m t (.dec r u v)) 27
      (restaura {(marco p n xs t u v) with r11:=v+1,r28:=0} (escribe m r (lee m r-1)) 0 0) := by
  let s := marco p n xs t u v
  apply (accesoLiteral s m r p 1).trans
  refine Llega.mas (Paso.pos (v:=0) fila90 rfl) ?_
  simp only [pon25]
  refine Llega.mas (Paso.cero fila91 rfl) ?_
  have h : lee m r = lee m r-1+1 := by omega
  refine Llega.mas (Paso.pos (v:=lee m r-1) fila109 h) ?_
  simp only [pon32]
  exact segundo s m r (lee m r-1) v

private theorem out (p n : Nat) (xs : List Bool) (m r u : Nat) (t : Instruccion) :
    R 84 (despacho p n xs m t (.out r u)) (if lee m r=p then 211 else 113)
      (valorLeido (marco p n xs t u 0) m r p 0) := by
  have h := H100.InterpreteAcceso.OUTseleccionado (banco (marco p n xs t u 0)) m r p
  simp only [encaja] at h
  exact h

theorem outAcierta (p n : Nat) (xs : List Bool) (m r u : Nat) (t : Instruccion) (h : lee m r=p) :
    ∃ b, Llega ⟨84,banco (despacho p n xs m t (.out r u))⟩ ⟨211,b⟩ := by
  have path := out p n xs m r u t
  rw [ite_eq_left h] at path
  exact ⟨_,path⟩

theorem outContinua (p n : Nat) (xs : List Bool) (m r u : Nat) (t : Instruccion) (h : lee m r≠p) :
    R 84 (despacho p n xs m t (.out r u)) 27
      (restaura {(marco p n xs t u 0) with r11:=u+1,r27:=0} (escribe m r (lee m r)) 0 0) := by
  have path := out p n xs m r u t
  rw [ite_eq_right h] at path
  exact path.trans (primero (marco p n xs t u 0) m r (lee m r) u)

#print axioms avanzaInc
#print axioms avanzaDecCero
#print axioms avanzaDecPos
#print axioms outAcierta
#print axioms outContinua
end H12.Maquina
