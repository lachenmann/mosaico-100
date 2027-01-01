import Lector16
import Vuelta92
import Contrato92

/-! Recepción exacta del dato por el contrato aritmético original.
Se cuantifica sobre anchos arbitrariamente grandes. Se exige ejecutar
una ronda que termine con éxito. No hay oráculo para Emite. -/
namespace E16.Transporte
open H11.Fuente Etapa15 Mosaico96 Mosaico96.Enlace Mosaico96.Enlace92 E16.Lector

/-- Firmas de los resultados de la etapa 01, sin axiomas adicionales. -/
def Ida : Prop := ∀ {R W X d r : Nat} {fs : List Int},
    16 < R → R = 2^r → W = R^fs.length →
    0 < d → fs ≠ [] → binaria fs → X % W = semillas R fs →
    Enlace92.cumple R W X d → (d:Int) = 2*valorBits fs
def Vuelta : Prop := ∀ {R W X d : Nat} {fs : List Int},
    R = 2^(fs.length+1) → W = R^fs.length →
    4 ≤ fs.length → binaria fs → X % W = semillas R fs →
    W ≤ X → (d:Int) = 2*valorBits fs → Enlace92.cumple R W X d

def bits : Nat → Nat → List Int
| 0,_ => []
| k+1,v => (↑(v%2) : Int) :: bits k (v/2)

@[simp] theorem largo (k v : Nat) : (bits k v).length=k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [bits,ih]

theorem canon {k v : Nat} (h : v < 2^k) :
    binaria (bits (k+1) v) ∧ valorBits (bits (k+1) v) = ↑v := by
  induction k generalizing v with
  | zero =>
    have hv : v=0 := by rw [Nat.pow_zero] at h; omega
    subst v
    simp [bits,binaria,valorBits]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨hb,hv⟩ := ih (v:=v/2) (by omega)
    rw [bits,binaria,valorBits,hv]
    refine ⟨⟨⟨by omega,by omega⟩,?_,hb⟩,by omega⟩
    intro e
    have he := congrArg List.length e
    simp at he

theorem cabe {R : Nat} (hR : 4<R) {fs : List Int} (hb : binaria fs) :
    semillas R fs < R^fs.length := by
  induction fs with
  | nil => simp [semillas]
  | cons a fs ih =>
    rw [binaria] at hb
    have le := Nat.mul_le_mul_left R (ih hb.2.2)
    have ha := hb.1
    rw [Nat.mul_succ] at le
    rw [semillas,List.length_cons,Nat.pow_succ']
    omega

/-- Se impone un testigo de ronda y el valor de la palabra. -/
def Valida (fs : List Int) := ∃ v s : Nat, valorBits fs = ↑v ∧ ronda v s = true

def Cierre (d R X : Nat) (fs : List Int) : Prop :=
  binaria fs ∧ fs ≠ [] ∧ Valida fs ∧
  X % R^fs.length = semillas R fs ∧ Enlace92.cumple R (R^fs.length) X d

theorem sonido (necesario : Ida) {i p R r X : Nat} {fs : List Int} (hi : 0<i) (hp : 0<p)
    (hR : 16<R) (hr : R=2^r) (h : Cierre (2*q i*(p*p)) R X fs) : Emite i p := by
  obtain ⟨hb,hn,⟨v,s,hv,hs⟩,hx,h⟩ := h
  have hd := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) (qpos i)) (Nat.mul_pos hp hp)
  have eq := necesario (fs:=fs) hR hr rfl hd hn hb hx h
  rw [hv] at eq
  exact (lector hi hp).mp ⟨v,s,by omega,hs⟩

theorem arbitrario (suficiente : Vuelta) {i p : Nat} (hi : 0<i) (hp : 0<p) (h : Emite i p) (umbral : Nat) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, ∃ fs : List Int, fs.length=k+1 ∧
      let R := 2^(k+2)
      umbral < R ∧ ∀ t : Nat, 0<t →
        Cierre (2*q i*(p*p)) R (semillas R fs + R^fs.length*t) fs := by
  obtain ⟨v,s,hv,hs⟩ := (lector hi hp).mpr h
  refine ⟨umbral+v+4,?_⟩
  intro k hk
  have hl : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨hb,ev⟩ := canon (k:=k) (v:=v) (by omega)
  let fs := bits (k+1) v
  have len : fs.length=k+1 := largo _ _
  let R := 2^(k+2)
  have hR : k+2<R := Nat.lt_two_pow_self
  have gr : 16<R := Nat.lt_of_lt_of_le (show 16 < (2:Nat)^5 by decide)
    (Nat.pow_le_pow_right (by decide) (show 5≤k+2 by omega))
  have eq : R=2^(fs.length+1) := by rw [len]
  refine ⟨fs,len,show umbral<R by omega,?_⟩
  intro t ht
  have hsmall : semillas R fs < R^fs.length := cabe (by omega) hb
  have hx : (semillas R fs + R^fs.length*t) % R^fs.length = semillas R fs := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]
  have tail := Nat.le_mul_of_pos_right (R^fs.length) ht
  have ne : fs≠[] := by intro he; rw [he,List.length_nil] at len; omega
  have efs : valorBits fs = ↑v := ev
  exact ⟨hb,ne,⟨v,s,ev,hs⟩,hx,suficiente (d:=2*q i*(p*p)) (fs:=fs) eq rfl (by omega) hb hx
    (Nat.le_trans tail (Nat.le_add_left _ _)) (by rw [efs]; omega)⟩

theorem exactitud (ida : Ida) (vuelta : Vuelta) {i p : Nat} (hi : 0<i) (hp : 0<p) (umbral : Nat) :
    Emite i p ↔ ∃ r X fs, umbral < 2^r ∧ 16<2^r ∧
      Cierre (2*q i*(p*p)) (2^r) X fs := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := arbitrario vuelta hi hp h (umbral+16)
    obtain ⟨fs,_,hr,ht⟩ := hk k (Nat.le_refl k)
    exact ⟨k+2,_,fs,by omega,by omega,ht 1 (by decide)⟩
  · rintro ⟨r,X,fs,_,hr,h⟩
    exact sonido ida hi hp hr rfl h

#print axioms canon
#print axioms cabe
#print axioms sonido
#print axioms arbitrario
#print axioms exactitud
end E16.Transporte
