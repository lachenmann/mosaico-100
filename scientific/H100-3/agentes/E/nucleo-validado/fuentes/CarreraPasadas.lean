import MaquinaLista

namespace H12.Maquina
open H100.Interprete H11.Fuente

def retorno (p n : Nat) (xs : List Bool) (mem j : Nat)
    (trabajo : Instruccion) (residuos : Guardado) : Registros :=
  { r1:=p, r9:=n, r10:=cinta xs, r11:=j+1,
    r14:=op trabajo, r15:=reg trabajo, r16:=uno trabajo, r17:=dos trabajo,
    r25:=residuos.codigo, r26:=residuos.operador, r27:=residuos.destino,
    r28:=residuos.alterno, r39:=mem }

theorem preparaRetorno (p n : Nat) (xs : List Bool) (mem j : Nat)
    (trabajo : Instruccion) (residuos : Guardado) :
    R 27 (retorno p n xs mem j trabajo residuos) 37
      (vuelta {r1:=p,r10:=cinta xs,r39:=mem} n n (j+1) xs trabajo residuos) := by
  let s := retorno p n xs mem j trabajo residuos
  have u := copia27 s (cinta xs) 0 0
  have v := copia32 {s with r6:=cinta xs} n 0 0
  simp only [Nat.zero_add] at u v
  exact u.trans v

theorem siguientePasada (p n : Nat) (xs : List Bool) (mem j : Nat)
    (trabajo : Instruccion) (residuos : Guardado) (pg : List Instruccion) (i : Instruccion)
    (val : lista n n xs = some pg) (hj : j < n) (sel : pg[j]? = some i) :
    ∃ t, R 27 (retorno p n xs mem j trabajo residuos) 84
      (listo {r1:=p,r10:=cinta xs,r39:=mem} n t (guarda i)) := by
  have tramo := listaLiteral {r1:=p,r10:=cinta xs,r39:=mem} n n (j+1) xs trabajo residuos (by omega)
  rw [val] at tramo
  obtain ⟨t,l⟩ := tramo
  rw [elegidoObtener pg j residuos i sel] at l
  exact ⟨t,(preparaRetorno ..).trans l⟩

#print axioms siguientePasada
end H12.Maquina
