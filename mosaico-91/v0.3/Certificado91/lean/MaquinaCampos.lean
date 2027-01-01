import MaquinaTransporte

namespace H12.Maquina
open H100.Interprete H11.Fuente

@[simp] def lectura (s : Registros) (bs : List Bool) (f : Nat) : Registros :=
  {s with r3:=0,r4:=0,r6:=cinta bs,r7:=0,r8:=f,r18:=0,r20:=0,r21:=0,r23:=0}

def Rechaza (k : Nat) (s : Registros) := ∃ t, R k s 212 t

theorem aRechazo {k s j t} (h : R k s j t) (ht : Rechaza j t) : Rechaza k s := by
  obtain ⟨v,hv⟩ := ht
  exact ⟨v,h.trans hv⟩

theorem leer42 (s : Registros) (bs : List Bool) (f : Nat) (tail : List Bool)
    (h : campo bs=some (f,tail)) : R 42 (lectura s bs 0) 43 (lectura s tail f) := by
  avanzaI fila42
  apply (campoValido {(lectura s bs 0) with r18:=1} bs 0 f tail h).trans
  avanzaZ fila132
  avanzaP fila133 con 0
  exact .id _

theorem truncado42 (s : Registros) (bs : List Bool)
    (h : campo bs=none) : Rechaza 42 (lectura s bs 0) := by
  refine ⟨{lectura s bs 0 with r18:=1,r6:=0,r4:=1,r8:=0+bs.length},?_⟩
  avanzaI fila42
  simpa using campoInvalido {(lectura s bs 0) with r18:=1} bs 0 h

theorem leer54 (s : Registros) (bs : List Bool) (f : Nat) (tail : List Bool)
    (h : campo bs=some (f,tail)) : R 54 (lectura s bs 0) 55 (lectura s tail f) := by
  avanzaI fila54
  apply (campoValido {(lectura s bs 0) with r20:=1} bs 0 f tail h).trans
  avanzaZ fila132
  avanzaZ fila133
  avanzaP fila134 con 0
  exact .id _

theorem truncado54 (s : Registros) (bs : List Bool)
    (h : campo bs=none) : Rechaza 54 (lectura s bs 0) := by
  refine ⟨{lectura s bs 0 with r20:=1,r6:=0,r4:=1,r8:=0+bs.length},?_⟩
  avanzaI fila54
  simpa using campoInvalido {(lectura s bs 0) with r20:=1} bs 0 h

theorem leer57 (s : Registros) (bs : List Bool) (f : Nat) (tail : List Bool)
    (h : campo bs=some (f,tail)) : R 57 (lectura s bs 0) 58 (lectura s tail f) := by
  avanzaI fila57
  apply (campoValido {(lectura s bs 0) with r21:=1} bs 0 f tail h).trans
  avanzaZ fila132
  avanzaZ fila133
  avanzaZ fila134
  avanzaP fila135 con 0
  exact .id _

theorem truncado57 (s : Registros) (bs : List Bool)
    (h : campo bs=none) : Rechaza 57 (lectura s bs 0) := by
  refine ⟨{lectura s bs 0 with r21:=1,r6:=0,r4:=1,r8:=0+bs.length},?_⟩
  avanzaI fila57
  simpa using campoInvalido {(lectura s bs 0) with r21:=1} bs 0 h

theorem leer62 (s : Registros) (bs : List Bool) (f : Nat) (tail : List Bool)
    (h : campo bs=some (f,tail)) : R 62 (lectura s bs 0) 63 (lectura s tail f) := by
  avanzaI fila62
  apply (campoValido {(lectura s bs 0) with r23:=1} bs 0 f tail h).trans
  avanzaZ fila132
  avanzaZ fila133
  avanzaZ fila134
  avanzaZ fila135
  avanzaP fila136 con 0
  exact .id _

theorem truncado62 (s : Registros) (bs : List Bool)
    (h : campo bs=none) : Rechaza 62 (lectura s bs 0) := by
  refine ⟨{lectura s bs 0 with r23:=1,r6:=0,r4:=1,r8:=0+bs.length},?_⟩
  avanzaI fila62
  simpa using campoInvalido {(lectura s bs 0) with r23:=1} bs 0 h

end H12.Maquina
