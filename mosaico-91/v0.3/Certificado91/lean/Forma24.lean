import Digitos24

namespace E24.Forma
open E23.Sub E22.Cifras Mosaico96.Enlace

def filtro (l c : Nat) : Prop := (4194307*l/8+c)%1048576=0 ∧ (7*l/8)%2=0
def forma (D n x : Nat) := filtro (x%D) (cuenta D n (x/D))

variable {D a x n i : Nat}
theorem casos {l c : Nat} (hl : l≤7) (hc : c≤524287) :
    filtro l c ↔ (l=0 ∧ c=0) ∨ ((l=3 ∨ l=5) ∧ c=524287) ∨ (l=7 ∧ c=524286) := by
  unfold filtro
  have : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 ∨ l=7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

theorem pasa (hr : D=2^a) (hd : 8≤D) (hn : n=524287) (hx : parte (K D n) x) :
    forma D n x ↔ x=0 ∨ (∃b, x=sem D n b) ∨ ∃ i<n, x=ord D n i := by
  obtain ⟨hl,hh⟩ := separaD (l:=7) (h:=unos D n) hr (by omega) hx
  obtain ⟨hc,h0,ht,hs⟩ := limites hr hd hh
  rw [forma,casos hl (by omega)]
  constructor
  · have e := Nat.mod_add_div x D
    rintro (⟨g,f⟩|⟨g,f⟩|⟨g,f⟩)
    · rw [h0 f,Nat.mul_zero] at e
      exact .inl (by omega)
    · rw [ht (by omega)] at e
      right;left
      rcases g with g|g
      · exact ⟨false,by change x=K D n-4;unfold K;omega⟩
      · exact ⟨true,by change x=K D n-2;unfold K;omega⟩
    · obtain ⟨i,hi,he⟩ := hs (by omega)
      refine .inr (.inr ⟨i,hi,?_⟩)
      rw [ord,K,←he,Nat.mul_add,Nat.pow_succ']
      omega
  · rintro (rfl|⟨b,rfl⟩|⟨i,hi,rfl⟩)
    · left; simp [nada]
    · right;left
      have hb : resto b≤4 := by cases b <;> decide
      rw [sem,show K D n-resto b=(7-resto b)+D*unos D n by unfold K;omega,
          Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (show 7-resto b<D by omega),Nat.zero_add,
          Nat.mod_eq_of_lt (show 7-resto b<D by omega),completo hd]
      exact ⟨by cases b <;> decide,hn⟩
    · right;right
      have ge := Nat.mul_le_mul_left D (alto hd hr hi).1
      rw [ord,K,Nat.pow_succ',show 7+D*unos D n-D*D^i=7+D*(unos D n-D^i) by rw [Nat.mul_sub];omega,
          Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (show 7<D by omega),Nat.zero_add,Nat.mod_eq_of_lt (show 7<D by omega)]
      have := faltante hr hd hi
      omega

theorem valida {A Q : Type} {p : E23.Fiel.Banco A Q}
    (hd : 8≤E23.Fiel.D p) (hn : p.n=524287)
    (h : (E23.Fiel.codigo p).valida x) : forma (E23.Fiel.D p) p.n x := by
  obtain ⟨t,h⟩ := h
  apply (pasa (a:=p.a) rfl hd hn (E23.Fiel.lectura hd h).2.1).mpr
  cases h with
  | cero => exact .inl rfl
  | sem b => exact .inr (.inl ⟨b,rfl⟩)
  | ord hi _ _ => exact .inr (.inr ⟨_,hi,rfl⟩)

#print axioms casos
#print axioms pasa
#print axioms valida
end E24.Forma
