import REGDigitos
import Trayectoria

namespace H11.REGSublistas
open H11.Balance (pack Op aumentar disminuir guarda)
open H11.Trayectoria (Arista bit Ejecucion)
open H11.REGDigitos (digito seleccion)

/-- Hipótesis aritméticas de las máscaras después de identificar el calendario. -/
structure Mascaras (w n : Nat) (es : List α) (M : α → Nat) : Prop where
  base : 1<2^w
  cantidad : es.length < 2^w
  rango : ∀ e ∈ es, M e < (2^w)^(n+1)
  inclusion : ∀ e ∈ es, M e &&& Bloques.geometrica (2^w) n = M e
  suma : (es.map M).sum = Bloques.geometrica (2^w) n

def Elegida (B n : Nat) (es : List α) (M : α → Nat) (f : Nat → α) : Prop :=
  ∀ i, i<n → es.filter (fun e => seleccion B M e i) = [f i]

theorem hayElegida (w n : Nat) (es : List α) (M : α → Nat) (reserva : α)
    (h : Mascaras w n es M) : ∃ f, Elegida (2^w) n es M f := by
  let f := fun i => (es.filter (fun e => seleccion (2^w) M e i)).headD reserva
  refine ⟨f,?_⟩
  intro i hi
  obtain ⟨e,he⟩ := REGDigitos.seleccionUnica w n es M h.base h.cantidad h.rango h.inclusion h.suma i hi
  dsimp only [f]; rw [he]; simp

def subsuma (es : List α) (M : α → Nat) (F : α → Bool) : Nat := ((es.filter F).map M).sum

theorem filtraElegida (B n : Nat) (es : List α) (M : α → Nat) (f : Nat → α)
    (F : α → Bool) (elige : Elegida B n es M f) (i : Nat) (hi : i<n) :
    (es.filter F).filter (fun e => seleccion B M e i) = [f i].filter F := by
  calc
    _ = (es.filter (fun e => seleccion B M e i)).filter F := by
      simp [List.filter_filter,Bool.and_comm]
    _ = _ := by rw [elige i hi]

theorem subsumaElegida (w n : Nat) (es : List α) (M : α → Nat) (f : Nat → α)
    (F : α → Bool) (h : Mascaras w n es M) (elige : Elegida (2^w) n es M f) :
    subsuma es M F = pack (2^w) n (fun i => if F (f i) then 1 else 0) := by
  let B := 2^w
  have rep : (es.filter F).map M = (es.filter F).map (Balance.mascara B n (seleccion B M)) := by
    apply List.map_congr_left
    intro e mem
    have he : e∈es := (List.mem_filter.mp mem).1
    have bits := (REGDigitos.arista w n (M e) h.base (h.rango e he)).mp (h.inclusion e he)
    simpa [Balance.mascara,seleccion] using
      REGDigitos.reempacaArista B n (M e) (Nat.two_pow_pos w) (h.rango e he) bits.1 bits.2
  rw [subsuma,rep,Balance.superpone]
  apply Balance.extPack
  intro i hi
  rw [filtraElegida B n es M f F elige i hi]
  cases hecho : F (f i) <;> simp [hecho]

theorem subsumaBandera (w n : Nat) (es : List α) (M : α → Nat) (f : Nat → α)
    (g : α → Nat) (cota : ∀ e, g e≤1) (h : Mascaras w n es M)
    (elige : Elegida (2^w) n es M f) :
    subsuma es M (fun e => decide (g e=1)) = pack (2^w) n (fun i => g (f i)) := by
  rw [subsumaElegida w n es M f _ h elige]
  apply Balance.extPack
  intro i _
  have := cota (f i)
  by_cases he : g (f i)=1 <;> simp [he] <;> omega

theorem guardaElegida (w n X : Nat) (es : List α) (M : α → Nat) (f : Nat → α)
    (F : α → Bool) (h : Mascaras w n es M) (elige : Elegida (2^w) n es M f)
    (rango : X<(2^w)^(n+1)) :
    X &&& ((2^w-1)*subsuma es M F)=0 ↔ ∀ i, i<n → F (f i)=true → digito (2^w) X i=0 := by
  rw [subsuma,REGDigitos.guardaDeSublista w n X es M F h.base h.cantidad rango h.rango
    h.inclusion h.suma]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
  rw [filtraElegida _ n es M f F elige i hi]
  cases g : F (f i) <;> simp [g]

def ramaCero : Op → Nat → Bool
  | .cero j, r => decide (j=r)
  | _, _ => false

theorem guardaPorRegistro (op : Op) (x : Nat → Nat) :
    (∀ r, ramaCero op r = true → x r=0) ↔ guarda op x := by
  cases op <;> simp [ramaCero,guarda]

/-- Control, balances de registro y guardas usando subsumas enteras del compilador. -/
def Balances (B n ini fin : Nat) (es : List α) (M : α → Nat) (A : α → Arista)
    (X V I : Nat → Nat) : Prop :=
  (∀ l, subsuma es M (fun e => decide ((A e).origen=l)) + B^n*bit fin l =
      bit ini l+B*subsuma es M (fun e => decide ((A e).destino=l))) ∧
  (∀ r, X r+B*subsuma es M (fun e => decide (disminuir (A e).op r=1)) =
      I r+B*(V r+subsuma es M (fun e => decide (aumentar (A e).op r=1)))) ∧
  ∀ r, X r &&& ((B-1)*subsuma es M (fun e => ramaCero (A e).op r))=0

theorem caminoEntero (d n ini fin : Nat) (es : List α) (M : α → Nat) (A : α → Arista)
    (reserva : α) (X V ultimo I : Nat → Nat) (h : Mascaras (d+1) n es M)
    (inicial : ∀ r, I r<2^(d+1)) (rango : ∀ r, X r<(2^(d+1))^(n+1))
    (prefijo : ∀ r, V r<(2^(d+1))^n)
    (corte : ∀ r, X r = V r+(2^(d+1))^n*ultimo r)
    (alto : ∀ r, X r &&& (2^d*Bloques.geometrica (2^(d+1)) (n+1))=0) :
    ∃ f, Elegida (2^(d+1)) n es M f ∧
      (Balances (2^(d+1)) n ini fin es M A X V I ↔
       Ejecucion (fun i => A (f i)) n ini fin I (fun i r => digito (2^(d+1)) (X r) i)) := by
  let B := 2^(d+1)
  let H := 2^d
  let x := fun i r => digito B (X r) i
  have base : 2*H=B := by simp [B,H,Nat.pow_succ,Nat.mul_comm]
  have bp : 0<B := Nat.two_pow_pos _
  obtain ⟨f,hf⟩ := hayElegida (d+1) n es M reserva h
  refine ⟨f,hf,?_⟩
  have lim (i r : Nat) (hi : i<n+1) : x i r < H :=
    (REGDigitos.guardaAlta d (n+1) (X r) (rango r)).mp (alto r) i hi
  have criterio := Trayectoria.camino H n ini fin I x (fun i => A (f i))
    (Nat.two_pow_pos d) (fun r => base ▸ inicial r) lim
  rw [base] at criterio
  rw [←criterio]
  have orig (l : Nat) := subsumaElegida (d+1) n es M f (fun e => decide ((A e).origen=l)) h hf
  have dest (l : Nat) := subsumaElegida (d+1) n es M f (fun e => decide ((A e).destino=l)) h hf
  have decr (r : Nat) := subsumaBandera (d+1) n es M f (fun e => disminuir (A e).op r)
    (fun e => (Trayectoria.flagPequena (A e).op r).2) h hf
  have incr (r : Nat) := subsumaBandera (d+1) n es M f (fun e => aumentar (A e).op r)
    (fun e => (Trayectoria.flagPequena (A e).op r).1) h hf
  have hV (r : Nat) := (REGDigitos.corte B n (X r) (V r) (ultimo r) bp (rango r)
    (prefijo r) (corte r)).1
  have hX (r : Nat) : pack B (n+1) (fun i => x i r)=X r := REGDigitos.reconstruye B (n+1) _ bp (rango r)
  have locals (r : Nat) := guardaElegida (d+1) n (X r) es M f (fun e => ramaCero (A e).op r)
    h hf (rango r)
  unfold Balances
  apply and_congr
  · apply forall_congr'; intro l
    rw [orig l,dest l]; simp only [decide_eq_true_eq,bit,B]
  · apply and_congr
    · apply forall_congr'; intro r
      rw [decr r,incr r,hV r,hX r]
    · constructor
      · intro guards i hi
        apply (guardaPorRegistro _ _).1
        intro r activa; exact (locals r).mp (guards r) i hi activa
      · intro guards r; apply (locals r).mpr
        intro i hi activa; exact (guardaPorRegistro _ _).mpr (guards i hi) r activa

#print axioms subsumaElegida
#print axioms caminoEntero
end H11.REGSublistas
