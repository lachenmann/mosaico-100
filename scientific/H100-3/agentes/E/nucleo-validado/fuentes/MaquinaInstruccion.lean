import MaquinaDestinos
import MaquinaCampos

namespace H12.Maquina
open H100.Interprete H11.Fuente

/-- Marco de un descriptor en lectura. El resto del banco, incluida la fila seleccionada en pasadas anteriores, se conserva. -/
@[simp] def C (s : Registros) (n : Nat) (bs : List Bool) (o r u v d f : Nat) :=
  lectura {s with r9:=n,r12:=0,r14:=o,r15:=r,r16:=u,r17:=v,r19:=d,r22:=0,r24:=0,r33:=0,r34:=0} bs f

def inicialFila (s : Registros) (n : Nat) (bs : List Bool) := C s n bs 0 0 0 0 0 0

def finalFila (s : Registros) (n : Nat) (bs : List Bool) : Instruccion → Registros
  | .halt => C s n bs 0 0 0 0 0 0
  | .inc r u => C s n bs 1 r u 0 0 0
  | .dec r u v => C s n bs 2 r u v 0 0
  | .out r u => C s n bs 3 r u 0 0 0

private theorem op0 (s : Registros) (n : Nat) (bs : List Bool) : R 43
    (C s n bs 0 0 0 0 0 0) 66 (C s n bs 0 0 0 0 0 0) := by
  avanzaZ fila43; exact .id _

private theorem op1 (s : Registros) (n : Nat) (bs : List Bool) : R 43
    (C s n bs 0 0 0 0 0 1) 54 (C s n bs 1 0 0 0 0 0) := by
  avanzaP fila43 con 0
  avanzaZ fila44
  avanzaI fila47
  exact .id _

private theorem op2 (s : Registros) (n : Nat) (bs : List Bool) : R 43
    (C s n bs 0 0 0 0 0 2) 54 (C s n bs 2 0 0 0 1 0) := by
  avanzaP fila43 con 1
  avanzaP fila44 con 0
  avanzaZ fila45
  avanzaI fila48
  avanzaI fila49
  avanzaI fila50
  exact .id _

private theorem op3 (s : Registros) (n : Nat) (bs : List Bool) : R 43
    (C s n bs 0 0 0 0 0 3) 54 (C s n bs 3 0 0 0 0 0) := by
  avanzaP fila43 con 2
  avanzaP fila44 con 1
  avanzaP fila45 con 0
  avanzaZ fila46
  avanzaI fila51
  avanzaI fila52
  avanzaI fila53
  exact .id _

private theorem opFuera (s : Registros) (n k : Nat) (bs : List Bool) : Rechaza 43
    (C s n bs 0 0 0 0 0 (k+4)) := by
  refine ⟨C s n bs 0 0 0 0 0 k,?_⟩
  avanzaP fila43 con k+3
  avanzaP fila44 con k+2
  avanzaP fila45 con k+1
  avanzaP fila46 con k
  exact .id _

private theorem guardaR (s : Registros) (n o d r : Nat) (bs : List Bool) :
    R 55 (C s n bs o 0 0 0 d r) 57 (C s n bs o r 0 0 d 0) := by
  simpa using mover55 (C s n bs o 0 0 0 d 0) r 0

private theorem destinoBueno (s : Registros) (n o r d u : Nat) (bs : List Bool) (h : u<n) :
    R 58 (C s n bs o r 0 0 d u) 61 (C s n bs o r u 0 d 0) := by
  avanzaI fila58
  apply (validaDentro {(C s n bs o r 0 0 d u) with r22:=1} u n h).trans
  avanzaP fila152 con 0
  simpa using mover59 (C s n bs o r 0 0 d u) u 0

private theorem destinoMalo (s : Registros) (n o r d u : Nat) (bs : List Bool) (h : n≤u) :
    Rechaza 58 (C s n bs o r 0 0 d u) := by
  obtain ⟨t,ht⟩ := validaFuera {(C s n bs o r 0 0 d u) with r22:=1} u n h
  refine ⟨t,?_⟩; avanzaI fila58; exact ht

private theorem destino2Bueno (s : Registros) (n r u v : Nat) (bs : List Bool) (h : v<n) :
    R 63 (C s n bs 2 r u 0 0 v) 66 (C s n bs 2 r u v 0 0) := by
  avanzaI fila63
  apply (validaDentro {(C s n bs 2 r u 0 0 v) with r24:=1} v n h).trans
  avanzaZ fila152
  avanzaP fila153 con 0
  simpa using mover64 (C s n bs 2 r u 0 0 v) v 0

private theorem destino2Malo (s : Registros) (n r u v : Nat) (bs : List Bool) (h : n≤v) :
    Rechaza 63 (C s n bs 2 r u 0 0 v) := by
  obtain ⟨t,ht⟩ := validaFuera {(C s n bs 2 r u 0 0 v) with r24:=1} v n h
  refine ⟨t,?_⟩; avanzaI fila63; exact ht

private theorem dosCampos (s : Registros) (n o d r u : Nat) (xs ys zs : List Bool)
    (hr : campo xs=some (r,ys)) (hu : campo ys=some (u,zs)) :
    R 54 (C s n xs o 0 0 0 d 0) 58 (C s n zs o r 0 0 d u) := by
  apply (leer54 (C s n xs o 0 0 0 d 0) xs r ys hr).trans
  apply (guardaR s n o d r ys).trans
  exact leer57 (C s n ys o r 0 0 d 0) ys u zs hu

/-- Éxito o rechazo de la lectura del operando de registro y del primer destino. -/
private theorem campos (s : Registros) (n o d : Nat) (xs : List Bool) :
    match campo xs with
    | none => Rechaza 54 (C s n xs o 0 0 0 d 0)
    | some (r,ys) => match campo ys with
      | none => Rechaza 54 (C s n xs o 0 0 0 d 0)
      | some (u,zs) => if u<n then
          R 54 (C s n xs o 0 0 0 d 0) 61 (C s n zs o r u 0 d 0)
        else Rechaza 54 (C s n xs o 0 0 0 d 0) := by
  cases hr : campo xs with
  | none => exact truncado54 (C s n xs o 0 0 0 d 0) xs hr
  | some v =>
    obtain ⟨r,ys⟩ := v
    dsimp only
    have primera := (leer54 (C s n xs o 0 0 0 d 0) xs r ys hr).trans (guardaR s n o d r ys)
    cases hu : campo ys with
    | none => exact aRechazo primera (truncado57 (C s n ys o r 0 0 d 0) ys hu)
    | some v =>
      obtain ⟨u,zs⟩ := v
      have seg := dosCampos s n o d r u xs ys zs hr hu
      by_cases h : u<n
      · simpa only [h,ite_true] using seg.trans (destinoBueno s n o r d u zs h)
      · simpa only [h,ite_false] using aRechazo seg (destinoMalo s n o r d u zs (by omega))

private theorem otro (s : Registros) (n r u : Nat) (xs : List Bool) :
    match campo xs with
    | none => Rechaza 61 (C s n xs 2 r u 0 1 0)
    | some (v,ys) => if v<n then R 61 (C s n xs 2 r u 0 1 0) 66 (C s n ys 2 r u v 0 0)
      else Rechaza 61 (C s n xs 2 r u 0 1 0) := by
  have p : R 61 (C s n xs 2 r u 0 1 0) 62 (C s n xs 2 r u 0 0 0) := by
    avanzaP fila61 con 0; exact .id _
  cases hv : campo xs with
  | none => exact aRechazo p (truncado62 (C s n xs 2 r u 0 0 0) xs hv)
  | some w =>
    obtain ⟨v,ys⟩ := w
    have seg := p.trans (leer62 (C s n xs 2 r u 0 0 0) xs v ys hv)
    by_cases h : v<n
    · simpa only [h,ite_true] using seg.trans (destino2Bueno s n r u v ys h)
    · simpa only [h,ite_false] using aRechazo seg (destino2Malo s n r u v ys (by omega))

/-- Cada llamada del analizador devuelve en 66 los cuatro campos de la instrucción pública
    y la cola exacta, o termina en la fila de rechazo para un descriptor inválido. -/
theorem instruccionLiteral (s : Registros) (n : Nat) (xs : List Bool) :
    match instruccion n xs with
    | some (i,tail) => R 42 (inicialFila s n xs) 66 (finalFila s n tail i)
    | none => Rechaza 42 (inicialFila s n xs) := by
  cases ho : campo xs with
  | none =>
    have h : instruccion n xs=none := by simp [instruccion,ho]
    rw [h]; exact truncado42 (inicialFila s n xs) xs ho
  | some par =>
    obtain ⟨o,ys⟩ := par
    have lee := leer42 (inicialFila s n xs) xs o ys ho
    match o with
    | 0 =>
      have h : instruccion n xs=some (.halt,ys) := by simp [instruccion,ho]
      rw [h]; exact lee.trans (op0 s n ys)
    | 1 =>
      have tramo := lee.trans (op1 s n ys)
      have ops := campos s n 1 0 ys
      cases hr : campo ys with
      | none =>
        have v : instruccion n xs=none := by simp [instruccion,ho,hr]
        rw [v]
        exact aRechazo tramo (by simpa only [hr] using ops)
      | some par =>
        obtain ⟨r,zs⟩ := par
        cases hu : campo zs with
        | none =>
          have v : instruccion n xs=none := by simp [instruccion,ho,hr,hu]
          rw [v]
          exact aRechazo tramo (by simpa only [hr,hu] using ops)
        | some par =>
          obtain ⟨u,ws⟩ := par
          by_cases rango : u<n
          · have seg := tramo.trans (show R 54 (C s n ys 1 0 0 0 0 0) 61 (C s n ws 1 r u 0 0 0) from
              by simpa only [hr,hu,rango,ite_true] using ops)
            have ok : instruccion n xs=some (.inc r u,ws) := by simp [instruccion,ho,hr,hu,guard,rango]
            rw [ok]; apply seg.trans; avanzaZ fila61; exact .id _
          · have err : instruccion n xs=none := by simp [instruccion,ho,hr,hu,guard,rango]
            rw [err]
            exact aRechazo tramo (by simpa only [hr,hu,rango,ite_false] using ops)
    | 2 =>
      have tramo := lee.trans (op2 s n ys)
      have ops := campos s n 2 1 ys
      cases hr : campo ys with
      | none =>
        have v : instruccion n xs=none := by simp [instruccion,ho,hr]
        rw [v]
        exact aRechazo tramo (by simpa only [hr] using ops)
      | some par =>
        obtain ⟨r,zs⟩ := par
        cases hu : campo zs with
        | none =>
          have v : instruccion n xs=none := by simp [instruccion,ho,hr,hu]
          rw [v]
          exact aRechazo tramo (by simpa only [hr,hu] using ops)
        | some par =>
          obtain ⟨u,ws⟩ := par
          by_cases rango : u<n
          · have seg := tramo.trans (show R 54 (C s n ys 2 0 0 0 1 0) 61 (C s n ws 2 r u 0 1 0) from
              by simpa only [hr,hu,rango,ite_true] using ops)
            have fin := otro s n r u ws
            cases hv : campo ws with
            | none =>
              have v : instruccion n xs=none := by simp [instruccion,ho,hr,hu,hv,guard,rango]
              rw [v]; exact aRechazo seg (by simpa only [hv] using fin)
            | some par =>
              obtain ⟨v,ts⟩ := par
              by_cases hvn : v<n
              · have ok : instruccion n xs=some (.dec r u v,ts) := by simp [instruccion,ho,hr,hu,hv,guard,rango,hvn]
                rw [ok]
                have hfin : R 61 (C s n ws 2 r u 0 1 0) 66 (C s n ts 2 r u v 0 0) := by
                  simpa only [hv,hvn,ite_true] using fin
                exact seg.trans hfin
              · have err : instruccion n xs=none := by simp [instruccion,ho,hr,hu,hv,guard,rango,hvn]
                rw [err]; exact aRechazo seg (by simpa only [hv,hvn,ite_false] using fin)
          · have err : instruccion n xs=none := by simp [instruccion,ho,hr,hu,guard,rango]
            rw [err]
            exact aRechazo tramo (by simpa only [hr,hu,rango,ite_false] using ops)
    | 3 =>
      have tramo := lee.trans (op3 s n ys)
      have ops := campos s n 3 0 ys
      cases hr : campo ys with
      | none =>
        have v : instruccion n xs=none := by simp [instruccion,ho,hr]
        rw [v]
        exact aRechazo tramo (by simpa only [hr] using ops)
      | some par =>
        obtain ⟨r,zs⟩ := par
        cases hu : campo zs with
        | none =>
          have v : instruccion n xs=none := by simp [instruccion,ho,hr,hu]
          rw [v]
          exact aRechazo tramo (by simpa only [hr,hu] using ops)
        | some par =>
          obtain ⟨u,ws⟩ := par
          by_cases rango : u<n
          · have seg := tramo.trans (show R 54 (C s n ys 3 0 0 0 0 0) 61 (C s n ws 3 r u 0 0 0) from
              by simpa only [hr,hu,rango,ite_true] using ops)
            have ok : instruccion n xs=some (.out r u,ws) := by simp [instruccion,ho,hr,hu,guard,rango]
            rw [ok]; apply seg.trans; avanzaZ fila61; exact .id _
          · have err : instruccion n xs=none := by simp [instruccion,ho,hr,hu,guard,rango]
            rw [err]
            exact aRechazo tramo (by simpa only [hr,hu,rango,ite_false] using ops)
    | k+4 =>
      have h : instruccion n xs=none := by simp [instruccion,ho]
      rw [h]; exact aRechazo lee (opFuera s n k ys)

#print axioms instruccionLiteral
end H12.Maquina
