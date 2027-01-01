import MaquinaInstruccion
import MaquinaCabecera

namespace H12.Maquina
open H100.Interprete H11.Fuente

def op : Instruccion → Nat | .halt => 0 | .inc .. => 1 | .dec .. => 2 | .out .. => 3
def reg : Instruccion → Nat | .halt => 0 | .inc r _ | .dec r _ _ | .out r _ => r
def uno : Instruccion → Nat | .halt => 0 | .inc _ j | .dec _ j _ | .out _ j => j
def dos : Instruccion → Nat | .dec _ _ j => j | _ => 0

structure Guardado where
  codigo : Nat
  operador : Nat
  destino : Nat
  alterno : Nat

def guarda (i : Instruccion) : Guardado := ⟨op i,reg i,uno i,dos i⟩
instance : Coe Instruccion Guardado := ⟨guarda⟩
def Guardado.halt : Guardado := guarda .halt

def seleccion (s : Registros) (k b : Nat) (e : Guardado) : Registros :=
  {s with r11:=b,r13:=k,r25:=e.codigo,r26:=e.operador,r27:=e.destino,r28:=e.alterno}

def vuelta (s : Registros) (n k b : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :=
  C (seleccion s k b e) n xs (op a) (reg a) (uno a) (dos a) 0 0

theorem finalVuelta (s : Registros) (n k b : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
  finalFila (seleccion s k b e) n xs a = vuelta s n k b xs a e := by cases a <;> rfl

private theorem limpia38 (s : Registros) (x : Nat) :
    R 38 {s with r14:=x} 39 {s with r14:=0} := by
  induction x with
  | zero => avanzaZ fila38; exact .id _
  | succ x ih => avanzaP fila38 con x; exact ih

private theorem limpia39 (s : Registros) (x : Nat) :
    R 39 {s with r15:=x} 40 {s with r15:=0} := by
  induction x with
  | zero => avanzaZ fila39; exact .id _
  | succ x ih => avanzaP fila39 con x; exact ih

private theorem limpia40 (s : Registros) (x : Nat) :
    R 40 {s with r16:=x} 41 {s with r16:=0} := by
  induction x with
  | zero => avanzaZ fila40; exact .id _
  | succ x ih => avanzaP fila40 con x; exact ih

private theorem limpia41 (s : Registros) (x : Nat) :
    R 41 {s with r17:=x} 42 {s with r17:=0} := by
  induction x with
  | zero => avanzaZ fila41; exact .id _
  | succ x ih => avanzaP fila41 con x; exact ih

private theorem limpia69 (s : Registros) (x : Nat) :
    R 69 {s with r25:=x} 70 {s with r25:=0} := by
  induction x with
  | zero => avanzaZ fila69; exact .id _
  | succ x ih => avanzaP fila69 con x; exact ih

private theorem limpia72 (s : Registros) (x : Nat) :
    R 72 {s with r26:=x} 73 {s with r26:=0} := by
  induction x with
  | zero => avanzaZ fila72; exact .id _
  | succ x ih => avanzaP fila72 con x; exact ih

private theorem limpia75 (s : Registros) (x : Nat) :
    R 75 {s with r27:=x} 76 {s with r27:=0} := by
  induction x with
  | zero => avanzaZ fila75; exact .id _
  | succ x ih => avanzaP fila75 con x; exact ih

private theorem limpia78 (s : Registros) (x : Nat) :
    R 78 {s with r28:=x} 79 {s with r28:=0} := by
  induction x with
  | zero => avanzaZ fila78; exact .id _
  | succ x ih => avanzaP fila78 con x; exact ih

private theorem prepara (s : Registros) (n k b : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    R 37 (vuelta s n (k+1) b xs a e) 42 (inicialFila (seleccion s k b e) n xs) := by
  change R 37 _ _ _
  refine Llega.mas (Paso.pos (v:=k) fila37 rfl) ?_
  simp only [pon13]
  let t := vuelta s n k b xs a e
  apply (limpia38 t (op a)).trans
  apply (limpia39 {t with r14:=0} (reg a)).trans
  apply (limpia40 {t with r14:=0,r15:=0} (uno a)).trans
  exact limpia41 {t with r14:=0,r15:=0,r16:=0} (dos a)

private theorem guardaSeleccion (s : Registros) (n k : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    R 69 (vuelta s n k 0 xs a e) 37 (vuelta s n k 0 xs .halt a) := by
  let t := vuelta s n k 0 xs a e
  apply (limpia69 t e.codigo).trans
  apply (mover70 {t with r25:=0} (op a) 0).trans
  simp only [Nat.zero_add]
  let t1 := {t with r25:=op a,r14:=0}
  apply (limpia72 t1 e.operador).trans
  apply (mover73 {t1 with r26:=0} (reg a) 0).trans
  simp only [Nat.zero_add]
  let t2 := {t1 with r26:=reg a,r15:=0}
  apply (limpia75 t2 e.destino).trans
  apply (mover76 {t2 with r27:=0} (uno a) 0).trans
  simp only [Nat.zero_add]
  let t3 := {t2 with r27:=uno a,r16:=0}
  apply (limpia78 t3 e.alterno).trans
  apply (mover79 {t3 with r28:=0} (dos a) 0).trans
  simp only [Nat.zero_add]
  exact (Paso.salta fila81).llega

theorem eligeCero (s : Registros) (n k : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    R 66 (vuelta s n k 0 xs a e) 37 (vuelta s n k 0 xs a e) := (Paso.cero fila66 rfl).llega

theorem eligeUno (s : Registros) (n k : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    R 66 (vuelta s n k 1 xs a e) 37 (vuelta s n k 0 xs .halt a) := by
  refine Llega.mas (Paso.pos (v:=0) fila66 rfl) ?_
  simp only [pon11]
  refine Llega.mas (Paso.cero fila67 rfl) ?_
  exact guardaSeleccion s n k xs a e

theorem eligeMas (s : Registros) (n k b : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    R 66 (vuelta s n k (b+2) xs a e) 37 (vuelta s n k (b+1) xs a e) := by
  refine Llega.mas (Paso.pos (v:=b+1) fila66 rfl) ?_
  simp only [pon11]
  refine Llega.mas (Paso.pos (v:=b) fila67 rfl) ?_
  simp only [pon11]
  avanzaI fila68
  exact .id _

def elegido : Nat → Guardado → List Instruccion → Guardado
  | _, e, [] => e
  | 0,e,_::_ => e
  | 1,_,a::_ => a
  | b+2,e,_::xs => elegido (b+1) e xs

theorem yaElegido (xs : List Instruccion) (e : Guardado) : elegido 0 e xs=e := by cases xs <;> rfl
theorem elegidoIndice (xs : List Instruccion) (j : Nat) (e : Guardado) :
    elegido (j+1) e xs = (xs[j]?.map guarda).getD e := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem elegidoObtener (xs : List Instruccion) (j : Nat) (e : Guardado) (i : Instruccion)
    (h : xs[j]?=some i) : elegido (j+1) e xs=guarda i := by rw [elegidoIndice,h]; rfl

theorem elegidoReal (xs : List Instruccion) (j : Nat) (i : Instruccion) :
    elegido (j+1) (guarda i) xs=guarda (xs[j]?.getD i) := by
  rw [elegidoIndice]; cases xs[j]? <;> rfl

def listo (s : Registros) (n : Nat) (a : Instruccion) (e : Guardado) : Registros :=
  {(vuelta s n 0 0 [] a e) with r6:=0}

private theorem cierreBien (s : Registros) (n : Nat) (a : Instruccion) (e : Guardado) :
    R 37 (vuelta s n 0 0 [] a e) 84 (listo s n a e) := by
  refine Llega.mas (Paso.cero fila37 rfl) ?_
  refine Llega.mas (Paso.pos (v:=0) fila82 rfl) ?_
  simp only [pon6]
  exact (Paso.cero fila83 rfl).llega

private theorem cierreMal (s : Registros) (n : Nat) (x : Bool) (xs : List Bool) (a : Instruccion) (e : Guardado) :
    Rechaza 37 (vuelta s n 0 0 (x::xs) a e) := by
  let q := cinta (x::xs)-2
  have pos := cintaPos xs
  have tot : cinta (x::xs)=q+2 := by
    change 2*cinta xs+x.toNat = (2*cinta xs+x.toNat-2)+2
    omega
  refine ⟨{vuelta s n 0 0 (x::xs) a e with r6:=q},?_⟩
  refine Llega.mas (Paso.cero fila37 rfl) ?_
  refine Llega.mas (Paso.pos (v:=q+1) fila82 tot) ?_
  simp only [pon6]
  refine Llega.mas (Paso.pos (v:=q) fila83 rfl) ?_
  simp only [pon6]
  exact .id _

/-- Contrato universal de la pasada completa. Con código inválido devuelve 212, aun
    cuando la instrucción elegida precede al error. Con código válido devuelve en 84 la
    instrucción indexada, deja vacía la cinta y preserva el banco exterior. -/
theorem listaLiteral (s : Registros) (n k b : Nat) (xs : List Bool) (a : Instruccion) (e : Guardado) (hb : b≤k) :
    match lista n k xs with
    | none => Rechaza 37 (vuelta s n k b xs a e)
    | some prog => ∃ t, R 37 (vuelta s n k b xs a e) 84 (listo s n t (elegido b e prog)) := by
  induction k generalizing b xs a e with
  | zero =>
    have eq : b=0 := by omega
    subst b
    cases xs with
    | nil => exact ⟨a,cierreBien s n a e⟩
    | cons x xs => exact cierreMal s n x xs a e
  | succ k ih =>
    have p := prepara s n k b xs a e
    have one := instruccionLiteral (seleccion s k b e) n xs
    cases hi : instruccion n xs with
    | none =>
      have err : lista n (k+1) xs=none := by simp [lista,hi]
      rw [err]; exact aRechazo p (by simpa only [hi] using one)
    | some par =>
      obtain ⟨instr,tail⟩ := par
      have h : R 42 (inicialFila (seleccion s k b e) n xs) 66 (vuelta s n k b tail instr e) := by
        simpa only [hi,finalVuelta] using one
      have seg := p.trans h
      cases b with
      | zero =>
        have start := seg.trans (eligeCero s n k tail instr e)
        have tailR := ih 0 tail instr e (by omega)
        cases hr : lista n k tail with
        | none =>
          have err : lista n (k+1) xs=none := by simp [lista,hi,hr]
          rw [err]; exact aRechazo start (by simpa only [hr] using tailR)
        | some prog =>
          have ok : lista n (k+1) xs=some (instr::prog) := by simp [lista,hi,hr]
          rw [ok]; simp only [hr] at tailR
          obtain ⟨t,ht⟩ := tailR
          exact ⟨t,start.trans (by simpa only [yaElegido] using ht)⟩
      | succ b =>
        cases b with
        | zero =>
          have start := seg.trans (eligeUno s n k tail instr e)
          have tailR := ih 0 tail .halt instr (by omega)
          cases hr : lista n k tail with
          | none =>
            have err : lista n (k+1) xs=none := by simp [lista,hi,hr]
            rw [err]; exact aRechazo start (by simpa only [hr] using tailR)
          | some prog =>
            have ok : lista n (k+1) xs=some (instr::prog) := by simp [lista,hi,hr]
            rw [ok]; simp only [hr] at tailR
            obtain ⟨t,ht⟩ := tailR
            rw [yaElegido] at ht
            exact ⟨t,start.trans ht⟩
        | succ b =>
          have start := seg.trans (eligeMas s n k b tail instr e)
          have tailR := ih (b+1) tail instr e (by omega)
          cases hr : lista n k tail with
          | none =>
            have err : lista n (k+1) xs=none := by simp [lista,hi,hr]
            rw [err]; exact aRechazo start (by simpa only [hr] using tailR)
          | some prog =>
            have ok : lista n (k+1) xs=some (instr::prog) := by simp [lista,hi,hr]
            rw [ok]; simp only [hr] at tailR
            obtain ⟨t,ht⟩ := tailR
            exact ⟨t,start.trans ht⟩

theorem parserCompleto (e p : Nat) (he : 0<e) :
  match decodifica e with
  | none => Rechaza 0 (inicial e p)
  | some prog => ∃ n xs a, campo (carga e)=some (n,xs) ∧ 0<n ∧ lista n n xs=some prog ∧
      R 0 (inicial e p) 84 (listo {r1:=p,r10:=cinta xs} n a (guarda (prog[0]?.getD .halt))) := by
  cases hc : campo (carga e) with
  | none =>
    have err : decodifica e=none := by simp [carga] at hc; simp [decodifica,he,guard,hc]
    rw [err]; exact cabeceraTruncada e p he hc
  | some par =>
    obtain ⟨n,xs⟩ := par
    cases n with
    | zero =>
      have err : decodifica e=none := by simp [carga] at hc; simp [decodifica,he,guard,hc]
      rw [err]; exact cabeceraVacia e p xs he hc
    | succ k =>
      have hd : decodifica e=lista (k+1) (k+1) xs := by
        simp [carga] at hc; simp [decodifica,he,guard,hc]
      rw [hd]
      have start := cabecera e p (k+1) xs he hc (by omega)
      have estado : primera p (k+1) xs = vuelta {r1:=p,r10:=cinta xs} (k+1) (k+1) 1 xs .halt .halt := rfl
      rw [estado] at start
      have scanned := listaLiteral {r1:=p,r10:=cinta xs} (k+1) (k+1) 1 xs .halt .halt (by omega)
      cases hprog : lista (k+1) (k+1) xs with
      | none => exact aRechazo start (by simpa only [hprog] using scanned)
      | some prog =>
        simp only [hprog] at scanned
        obtain ⟨t,ht⟩ := scanned
        change R 37 _ 84 (listo _ _ _ (elegido (0+1) (guarda .halt) prog)) at ht
        rw [elegidoReal] at ht
        exact ⟨k+1,xs,t,rfl,by omega,hprog,start.trans ht⟩

theorem codigoInvalidoNuncaAcepta (e p : Nat) (he : 0<e) (err : decodifica e=none) :
    ¬Emite e p ∧ ∀ b, ¬ Llega ⟨0,banco (inicial e p)⟩ ⟨211,b⟩ := by
  refine ⟨invalidoSilencioso e p err,?_⟩
  have hi := parserCompleto e p he
  simp only [err] at hi
  obtain ⟨t,ht⟩ := hi
  intro b acc
  have h := terminalUnico ht acc (rechazaTerminal _) (aceptaTerminal _)
  exact (by decide : (212:Nat) ≠ 211) (congrArg Estado.pc h)

#print axioms listaLiteral
#print axioms parserCompleto
#print axioms codigoInvalidoNuncaAcepta
end H12.Maquina
