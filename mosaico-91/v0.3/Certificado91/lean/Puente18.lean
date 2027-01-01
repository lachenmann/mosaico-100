import Cinta18
import Puente16
/-!
El cierre nuevo solo exige la lista de fichas planas y el contrato de transporte.
La hipótesis Ejecuta queda separada y habla de la máquina, sin mencionar fichas.
-/
namespace E18.Puente
open E18.Cinta E17.Fichas E16.Transporte E16.Lector
open Mosaico96 Mosaico96.Enlace Mosaico96.Enlace92 Etapa15 H11.Fuente

def entero (b : Bool) : Int := if b then 1 else 0
def numero : List Bool → Nat
  | [] => 1
  | b::bs => (if b then 1 else 0) + 2*numero bs

theorem representa {v : Nat} (h : 0<v) : ∃ ps, numero ps=v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hv : v = 1
    · exact ⟨[],hv.symm⟩
    obtain ⟨ps,e⟩ := ih (v/2) (by omega) (by omega)
    by_cases par : v%2=0
    · exact ⟨false::ps,by simp [numero,e]; omega⟩
    · exact ⟨true::ps,by simp [numero,e]; omega⟩

theorem ceros (k : Nat) :
    binaria ((List.replicate k false).map entero) ∧
    valorBits ((List.replicate k false).map entero)=0 := by
  induction k with
  | zero => simp [valorBits,binaria]
  | succ k ih =>
    rw [List.replicate_succ,List.map_cons,binaria,valorBits,ih.2]
    exact ⟨⟨by decide,fun _ => rfl,ih.1⟩,rfl⟩

theorem cifras (ps : List Bool) (k : Nat) :
    binaria ((E18.Cinta.palabra ps k).map entero) ∧
    valorBits ((E18.Cinta.palabra ps k).map entero)=↑(numero ps) := by
  induction ps with
  | nil =>
    obtain ⟨h,e⟩ := ceros (k+1)
    simp only [E18.Cinta.palabra,List.nil_append,List.map_cons,binaria,valorBits,e]
    exact ⟨⟨by decide,by simp,h⟩,rfl⟩
  | cons b ps ih =>
    change binaria (entero b::(E18.Cinta.palabra ps k).map entero) ∧
      valorBits (entero b::(E18.Cinta.palabra ps k).map entero) = ↑(numero (b::ps))
    rw [binaria,valorBits,ih.2]
    refine ⟨⟨by cases b <;> decide,by simp [E18.Cinta.palabra],ih.1⟩,?_⟩
    cases b <;> simp [numero,entero]

variable {S Γ : Type} (M : Motor S Γ)

/-- Condición sobre la cinta y el algoritmo. El último 1 de la entrada
queda implícito en numero. Las casillas siguientes son blancos de trabajo. -/
def Ejecuta := ∀ ps, (∃ k, Admite M ps k) ↔ ∃ s, ronda (numero ps) s=true

/-- No se incluye una ronda aceptante en el predicado de cierre. -/
def CierrePlano (d R X : Nat) (bs : List Bool) : Prop :=
  Techo M bs ∧ X % R^bs.length = semillas R (bs.map entero) ∧
    Enlace92.cumple R (R^bs.length) X d

variable {M}
theorem traduce (sim : Ejecuta M) {d R X : Nat} {bs : List Bool}
    (h : CierrePlano M d R X bs) : Cierre d R X (bs.map entero) := by
  obtain ⟨ht,hx,ha⟩ := h
  obtain ⟨ps,k,rfl,hc⟩ := techo_iff.mp ht
  obtain ⟨s,hs⟩ := (sim ps).mp ⟨k,hc⟩
  obtain ⟨hb,hv⟩ := cifras ps k
  exact ⟨hb,by simp [E18.Cinta.palabra],⟨numero ps,s,hv,hs⟩,by simpa using hx,by simpa using ha⟩

theorem sonidoPlano (ida : Ida) (sim : Ejecuta M)
    {i p R r X : Nat} {bs : List Bool} (hi : 0<i) (hp : 0<p)
    (hR : 16<R) (hr : R=2^r)
    (h : CierrePlano M (2*q i*(p*p)) R X bs) : Emite i p :=
  E16.Transporte.sonido ida hi hp hR hr (traduce sim h)

theorem arbitrarioPlano (vuelta : Vuelta) (sim : Ejecuta M)
    {i p : Nat} (hi : 0<i) (hp : 0<p) (h : Emite i p) (umbral : Nat) :
    ∃ w₀ : Nat, ∀ w ≥ w₀, ∃ bs : List Bool, bs.length=w ∧
      let R := 2^(w+1)
      umbral < R ∧ 16<R ∧ ∀ t : Nat, 0<t →
        CierrePlano M (2*q i*(p*p)) R (semillas R (bs.map entero) + R^w*t) bs := by
  obtain ⟨v,s,hv,hs⟩ := (lector hi hp).mpr h
  have hd := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) (qpos i)) (Nat.mul_pos hp hp)
  obtain ⟨ps,e⟩ := representa (v:=v) (by omega)
  subst v
  obtain ⟨k,hk⟩ := (sim ps).mpr ⟨s,hs⟩
  refine ⟨ps.length+k+2+umbral+16,?_⟩
  intro w hw
  obtain ⟨bs,len,te,eq⟩ := E18.Cinta.arbitrario hk w (by omega)
  let R := 2^(w+1)
  have gr : w+1<R := Nat.lt_two_pow_self
  refine ⟨bs,len,show umbral<R by omega,show 16<R by omega,?_⟩
  intro t ht
  have fm := cifras ps (w-ps.length-2)
  rw [←eq] at fm
  have hm : (bs.map entero).length=w := by simpa using len
  have hr : R=2^((bs.map entero).length+1) := by rw [hm]
  have small := cabe (R:=R) (by omega) fm.1
  rw [hm] at small
  have hx : (semillas R (bs.map entero) + R^w*t) % R^w = semillas R (bs.map entero) := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have tail := Nat.le_mul_of_pos_right (R^w) ht
  have hval : (↑(2*q i*(p*p)) : Int) = 2*valorBits (bs.map entero) := by rw [fm.2]; omega
  unfold CierrePlano
  rw [len]
  exact ⟨te,hx,vuelta (fs:=bs.map entero) hr (by rw [hm]) (by omega) fm.1 hx
    (Nat.le_trans tail (Nat.le_add_left _ _)) hval⟩

theorem exacto (ida : Ida) (vuelta : Vuelta) (sim : Ejecuta M)
    {i p : Nat} (hi : 0<i) (hp : 0<p) (umbral : Nat) :
    Emite i p ↔ ∃ r X bs, umbral<2^r ∧ 16<2^r ∧
      CierrePlano M (2*q i*(p*p)) (2^r) X bs := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := arbitrarioPlano vuelta sim hi hp h umbral
    obtain ⟨bs,_,a,b,t⟩ := hw w (Nat.le_refl w)
    exact ⟨w+1,_,bs,a,b,t 1 (by decide)⟩
  · rintro ⟨r,X,bs,_,hR,h⟩
    exact sonidoPlano ida sim hi hp hR rfl h

#print axioms representa
#print axioms cifras
#print axioms traduce
#print axioms sonidoPlano
#print axioms arbitrarioPlano
#print axioms exacto
end E18.Puente
