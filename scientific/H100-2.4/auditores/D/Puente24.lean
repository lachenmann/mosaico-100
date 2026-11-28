import Certificado100
import Teorias22
import MaquinaTransporte

namespace H24.Puente
open H11.Fuente H22.Teorias H21.Enunciado

/-- Transporte inyectivo del texto binario; la lista se recorre de izquierda a derecha. -/
def palabra : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * palabra bs + b.toNat

theorem positiva (bs : List Bool) : 0 < palabra bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp only [palabra]; omega

theorem texto (bs : List Bool) : H12.Maquina.carga (palabra bs) = bs.reverse := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [palabra,H12.Maquina.cargaPaso _ (by have := positiva bs; omega), List.reverse_cons]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
      rw [show (2*palabra bs+_)/2=palabra bs by omega,ih] <;>
      simp [Nat.testBit_zero,Nat.add_mod]

def unario : Nat → List Bool
  | 0 => [false]
  | n+1 => true :: unario n

private theorem leeUnario (n : Nat) (resto : List Bool) :
    campo (unario n ++ resto) = some (n, resto) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unario,campo,ih]

def campos : Instruccion → List Nat
  | .halt => [0]
  | .inc r j => [1,r,j]
  | .dec r j k => [2,r,j,k]
  | .out r j => [3,r,j]

def valida (n : Nat) : Instruccion → Prop
  | .halt => True
  | .inc _ j | .out _ j => j < n
  | .dec _ j k => j < n ∧ k < n

def cuerpo (pg : List Instruccion) := pg.flatMap (fun i => (campos i).flatMap unario)
def codigo (pg : List Instruccion) := palabra (unario pg.length ++ cuerpo pg).reverse

private theorem leeInstruccion {n : Nat} (i : Instruccion) (h : valida n i) (xs : List Bool) :
    instruccion n ((campos i).flatMap unario ++ xs) = some (i,xs) := by
  cases i <;> simp_all [valida,campos,List.append_assoc,instruccion,leeUnario,guard]

private theorem leeCuerpo (n : Nat) (pg : List Instruccion) (h : ∀ i ∈ pg, valida n i) :
    lista n pg.length (cuerpo pg) = some pg := by
  induction pg with
  | nil => rfl
  | cons i pg ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.length_cons,lista,cuerpo,List.flatMap_cons]
    rw [leeInstruccion _ h1]
    unfold cuerpo at h2
    simp [h2]

theorem decodificaCodigo (pg : List Instruccion) (hn : 0 < pg.length) (h : ∀ i ∈ pg, valida pg.length i) :
    decodifica (codigo pg) = some pg := by
  have hc : H12.Maquina.carga (codigo pg) = unario pg.length ++ cuerpo pg := by
    simp [codigo,texto]
  have hp : 0 < codigo pg := positiva _
  change (do guard (0 < codigo pg); let (n,tl) ← campo (H12.Maquina.carga (codigo pg)); guard (0<n); lista n n tl) = _
  simp [hp,hc,leeUnario,hn,guard,leeCuerpo _ _ h]

/-- Registros privados del programa simulado se desplazan. El registro cero queda silencioso. -/
def publica (r : Nat) : Instruccion → Instruccion
  | .halt => .halt
  | .inc x j => .inc (x+1) j
  | .dec x j k => .dec (x+1) j k
  | .out x j => .out (if x=r then x+1 else 0) j

def sube (s : Config) : Config := ⟨s.pc, fun | 0 => 0 | i+1 => s.r i⟩

private theorem actualizaSube (s : Config) (i v : Nat) :
    actualiza (sube s).r (i+1) v = (sube ⟨s.pc,actualiza s.r i v⟩).r := by
  funext j
  cases j <;> simp [sube,actualiza]

def esSalida (r : Nat) : Option Instruccion → Bool
  | some (.out x _) => x == r
  | _ => false

theorem pasoPublico (pg : List Instruccion) (r : Nat) (s : Config) :
    paso (pg.map (publica r)) (sube s) =
    (paso pg s).map (fun (t,q) => (sube t, if esSalida r pg[s.pc]? then q else none)) := by
  cases hi : pg[s.pc]? with
  | none => simp [paso,sube,hi]
  | some i =>
    cases i with
    | halt => simp [paso,sube,hi,publica]
    | inc x j =>
      simp [paso,hi,publica,esSalida,sube]
      exact actualizaSube s x _
    | dec x j k =>
      by_cases hz : s.r x = 0 <;> simp [paso,hi,publica,esSalida,sube,hz]
      exact actualizaSube s x _
    | out x j =>
      by_cases hx : x=r <;> by_cases hz : s.r x = 0 <;>
        simp_all [paso,sube,publica,esSalida]

private theorem inicio : sube inicial=inicial := by
  unfold sube inicial
  congr 1
  funext i
  cases i <;> rfl

theorem adelante {pg : List Instruccion} {s : Config} (r : Nat) (h : Alcanza pg s) :
    Alcanza (pg.map (publica r)) (sube s) := by
  induction h with
  | inicio => rw [inicio]; exact .inicio
  | sigue _ st ih =>
    exact Alcanza.sigue ih (by rw [pasoPublico, st]; rfl)

theorem atras {pg : List Instruccion} {s : Config} (r : Nat) (h : Alcanza (pg.map (publica r)) s) :
    ∃ t, Alcanza pg t ∧ sube t=s := by
  induction h with
  | inicio => exact ⟨inicial,.inicio,inicio⟩
  | sigue _ st ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    rw [pasoPublico] at st
    cases hpaso : paso pg t with
    | none => simp [hpaso] at st
    | some z =>
      obtain ⟨u,q⟩ := z
      simp [hpaso] at st
      exact ⟨u,.sigue ht hpaso,st.1⟩

def publicaP (pg : List Instruccion) (r p : Nat) : Prop :=
  ∃ s t, Alcanza pg s ∧ esSalida r pg[s.pc]? = true ∧ paso pg s=some (t,some p)

theorem proyecta (pg : List Instruccion) (hn : 0<pg.length) (hv : ∀ i ∈ pg, valida pg.length i)
    (r p : Nat) : publicaP pg r p ↔ Emite (codigo (pg.map (publica r))) p := by
  have hdec := decodificaCodigo (pg.map (publica r)) (by simpa using hn) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have := hv i hi
    cases i <;> simp_all [publica,valida])
  constructor
  · rintro ⟨s,t,hs,hr,hst⟩
    exact ⟨_,sube s,sube t,hdec,adelante r hs,by simp [pasoPublico,hst,hr]⟩
  · rintro ⟨prog,s,t,hd,hs,hst⟩
    rw [hdec] at hd
    cases hd
    obtain ⟨u,hu,rfl⟩ := atras r hs
    rw [pasoPublico] at hst
    cases h : paso pg u with
    | none => simp [h] at hst
    | some z =>
      obtain ⟨v,q⟩ := z
      cases hr : esSalida r pg[u.pc]? <;> simp [h,hr] at hst
      exact ⟨u,v,hu,hr,by rw [h,hst.2]⟩

theorem teoremaPublico (pg : List Instruccion) (hn : 0<pg.length) (hv : ∀ i ∈ pg, valida pg.length i)
    (r p : Nat) (hp : 0<p) :
    publicaP pg r p ↔ ∃ z : Fin 45 → Positivo, H23.Fisico100.satisface (codigo (pg.map (publica r))) p z :=
  (proyecta pg hn hv r p).trans (H23.Terminal.emision _ p (positiva _) hp)

inductive Linea where
  | ax (dia conclusion : Nat)
  | regla (dia : Nat) (instancia : Regla)
  deriving Repr

def Linea.concl : Linea → Nat
  | .ax _ p => p
  | .regla _ r => r.2

def habil (t : Presentacion) (xs : List Nat) : Linea → Bool
  | .ax s p => decide (p ∈ t.axiomas s)
  | .regla s r => decide (r ∈ t.reglas s) && r.1.all (fun p => decide (p ∈ xs))

/-- Cada línea válida agrega su conclusión. Una línea inhabilitada se descarta. -/
def aplica (t : Presentacion) (xs : List Nat) (l : Linea) : List Nat :=
  if habil t xs l then l.concl :: xs else xs

def ejecuta (t : Presentacion) (ls : List Linea) (xs : List Nat) :=
  ls.foldl (aplica t) xs

private theorem conserva (t : Presentacion) (xs : List Nat) (l : Linea) :
    xs ⊆ aplica t xs l := by
  intro a h
  unfold aplica
  split <;> simp_all

private theorem sigue (t : Presentacion) (l : Linea) {xs ys : List Nat} (h : xs ⊆ ys)
    (hl : habil t xs l = true) : habil t ys l = true := by
  cases l <;> simp_all [habil, List.all_eq_true]
  exact fun a ha => h (hl.2 _ ha)

private theorem mono (t : Presentacion) (l : Linea) {xs ys : List Nat} (h : xs ⊆ ys) :
    aplica t xs l ⊆ aplica t ys l := by
  intro a ha
  by_cases hl : habil t xs l = true
  · simpa [aplica,hl,sigue t l h hl] using
      ((show a = l.concl ∨ a ∈ xs from by simpa [aplica,hl] using ha).imp_right (fun q => h q))
  · exact conserva t ys l (h (by simpa [aplica,hl] using ha))

private theorem conservaLista (t : Presentacion) (ls : List Linea) (xs : List Nat) :
    xs ⊆ ejecuta t ls xs := by
  induction ls generalizing xs with
  | nil => exact fun _ h => h
  | cons l ls ih => exact fun _ h => ih _ (conserva t xs l h)

private theorem monoLista (t : Presentacion) (ls : List Linea) {xs ys : List Nat} (h : xs ⊆ ys) :
    ejecuta t ls xs ⊆ ejecuta t ls ys := by
  induction ls generalizing xs ys with
  | nil => exact h
  | cons l ls ih => exact ih (mono t l h)

private theorem reunidas (t : Presentacion) (ps : List Nat)
    (h : ∀ p ∈ ps, ∃ ls, p ∈ ejecuta t ls []) :
    ∃ ls, ps ⊆ ejecuta t ls [] := by
  induction ps with
  | nil => exact ⟨[],by simp⟩
  | cons p ps ih =>
    obtain ⟨u,hu⟩ := h p (by simp)
    obtain ⟨v,hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨u++v,?_⟩
    intro a ha
    change a ∈ (u++v).foldl (aplica t) []
    rw [List.foldl_append]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact conservaLista t v _ hu
    · exact monoLista t v (show [] ⊆ ejecuta t u [] by simp) (hv ha)

private theorem sonidoLista (t : Presentacion) (ls : List Linea) (S : Nat → Prop)
    (hS : Cerrado t S) (xs : List Nat) (hxs : ∀ p ∈ xs, S p) :
    ∀ p ∈ ejecuta t ls xs, S p := by
  induction ls generalizing xs with
  | nil => exact hxs
  | cons l ls ih =>
    apply ih (aplica t xs l)
    intro p hp
    by_cases h : habil t xs l = true
    · simp [aplica,h] at hp
      rcases hp with rfl|hp
      · cases l with
        | ax s p => exact hS.1 s p (by simpa [habil] using h)
        | regla s r =>
          simp [habil,List.all_eq_true] at h
          exact hS.2 s r h.1 (fun a ha => hxs a (h.2 a ha))
      · exact hxs _ hp
    · exact hxs _ (by simpa [aplica,h] using hp)

/-- Toda consecuencia y sólo ella tiene una derivación verificable de longitud finita. -/
theorem certificadoDeduccion (t : Presentacion) (p : Nat) :
    Dem t p ↔ ∃ ls : List Linea, p ∈ ejecuta t ls [] := by
  constructor
  · intro h
    apply h
    constructor
    · intro s a ha
      exact ⟨[.ax s a],by simp [ejecuta,aplica,habil,ha,Linea.concl]⟩
    · intro s r hr prem
      obtain ⟨v,hv⟩ := reunidas t r.1 prem
      have ok : habil t (ejecuta t v []) (.regla s r)=true := by
        simp [habil,hr,List.all_eq_true]
        exact fun a ha => hv ha
      refine ⟨v++[.regla s r],?_⟩
      change r.2 ∈ (v++[Linea.regla s r]).foldl (aplica t) []
      rw [List.foldl_append]
      change r.2 ∈ aplica t (ejecuta t v []) (.regla s r)
      simp [aplica,ok,Linea.concl]
  · rintro ⟨ls,hl⟩ S hS
    exact sonidoLista t ls S hS [] (by simp) _ hl

private theorem activa {t : Presentacion} {ls : List Linea} {l : Linea} (hl : l∈ls)
    {xs : List Nat} (hh : habil t xs l=true) :
    l.concl ∈ ejecuta t ls xs := by
  induction ls generalizing xs with
  | nil => simp at hl
  | cons m ms ih =>
    rcases List.mem_cons.mp hl with rfl|hm
    · exact conservaLista t ms _ (show l.concl ∈ aplica t xs l by simp [aplica,hh])
    · exact ih hm (sigue t l (conserva t xs m) hh)

def propuestas (t : Presentacion) (n : Nat) : List Linea :=
  (List.range (n+1)).flatMap (fun s =>
    (t.axiomas s).map (.ax s) ++ (t.reglas s).map (.regla s))

def historia (t : Presentacion) : Nat → List Linea
  | 0 => []
  | n+1 => historia t n ++ propuestas t n

theorem cubre (t : Presentacion) (n : Nat) :
    niveles t n ⊆ ejecuta t (historia t n) [] := by
  induction n with
  | zero => simp [niveles]
  | succ n ih =>
    intro a ha
    change a ∈ (historia t n ++ propuestas t n).foldl (aplica t) []
    rw [List.foldl_append]
    rcases (comprueba t n a).mp ha with hp|⟨s,hs,ha⟩|⟨s,r,hs,hr,hprem,rfl⟩
    · exact conservaLista t (propuestas t n) _ (ih hp)
    · have mem : Linea.ax s a ∈ propuestas t n :=
        List.mem_flatMap.mpr ⟨s, List.mem_range.mpr (by omega),
          List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩
      exact activa mem (by simp [habil,ha])
    · have mem : Linea.regla s r ∈ propuestas t n :=
        List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),
          List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
      apply activa mem
      simp [habil,hr,List.all_eq_true]
      intro a ha
      exact ih (hprem a ha)

def recuperarHasta (t : Presentacion) (p s : Nat) : Option (List Linea) :=
  let ls := historia t s
  if p ∈ ejecuta t ls [] then some ls else none

theorem recuperacion (t : Presentacion) (p : Nat) :
    Dem t p ↔ ∃ n ls, recuperarHasta t p n=some ls ∧ p∈ejecuta t ls [] := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (enumeracion t p).mp h
    have hc := cubre t n hn
    exact ⟨n,_,by simp [recuperarHasta,hc],hc⟩
  · rintro ⟨_,ls,_,h⟩
    exact (certificadoDeduccion t p).mpr ⟨ls,h⟩

/-- Regresión: una salida privada de valor 1 no se convierte en un teorema público. -/
theorem canalPrivado (p : Nat) (hp : 0<p) :
    ¬ ∃ z : Fin 45 → Positivo, H23.Fisico100.satisface
      (codigo ([Instruccion.inc 0 1,.out 0 2,.halt].map (publica 1))) p z := by
  let pg := [Instruccion.inc 0 1,.out 0 2,.halt]
  have hv : ∀ i ∈ pg, valida pg.length i := by
    intro i hi
    simp [pg] at hi
    rcases hi with rfl|rfl|rfl <;> simp [pg,valida]
  intro hz
  obtain ⟨s,_,_,h,_⟩ := (teoremaPublico pg (by decide) hv 1 p hp).mpr hz
  rcases s with ⟨pc,regs⟩
  cases pc with
  | zero => simp [pg,esSalida] at h
  | succ i =>
    cases i with
    | zero => simp [pg,esSalida] at h
    | succ i =>
      cases i <;> simp [pg,esSalida] at h

#print axioms decodificaCodigo
#print axioms proyecta
#print axioms teoremaPublico
#print axioms certificadoDeduccion
#print axioms recuperacion
#print axioms canalPrivado

end H24.Puente
