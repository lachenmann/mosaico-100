import Arrastre25

namespace E25.Ventanas
open E25.Arrastre
variable {v o r j : Nat} {a : Nat → Nat}

def marca (j : Nat) :=
  if j=0 then 49152 else if j=524288 then 8388600 else
  if j%524288=0 ∧ j≤22020096 then 8 else 0

theorem cotas (j : Nat) : marca j < radix := by
  unfold marca radix
  repeat' first | split | omega

theorem primera : marca (centro 1)=8388600 := by decide
theorem resto (h : 2≤r) (u : r≤42) : marca (centro r)=8 := by
  unfold centro marca
  repeat' first | split | omega

theorem cubre (h : marca j ≠ 0) : j=0 ∨ ∃ r, 1≤r ∧ r≤42 ∧ j=centro r := by
  by_cases e : j=0
  · exact .inl e
  right
  refine ⟨j/524288,?_⟩
  unfold marca at h
  unfold centro
  repeat' first | split at h | omega

theorem inicio (h : Expansion v a) (b : ∃ l≤7, a 0=65537*l) :
    (cifra v 0 &&& marca 0)=0 := by
  obtain ⟨l,hl,e⟩ := b
  have t : ∀ i : Fin 8, ((65537*i.val%radix) &&& marca 0)=0 := by decide
  rw [lee h (show pref a 0<radix^0 by simp [pref]),e]
  exact t ⟨l,by omega⟩

def Pasa (a : Nat → Nat) (r : Nat) :=
  if r=1 then (a (centro r)/8)%1048576=0 else (a (centro r)/8)%2=0

structure Seguridad (a : Nat → Nat) : Prop where
  arranque : ∃ l≤7, a 0=65537*l
  techo : ∀ j, a j≤42402024
  guarda : ∀ r, 1≤r → r≤42 → a (centro r-1)≤4444236

theorem lectura (h : Expansion v a) (s : Seguridad a) (l : 1≤r) (u : r≤42) :
    (cifra v (centro r) &&& marca (centro r))=0 ↔ Pasa a r := by
  have hp := protege s.techo (s.guarda r l u)
  rw [Nat.sub_add_cancel (show 1≤centro r by unfold centro;omega)] at hp
  rw [lee h hp]
  unfold Pasa
  split
  · subst r;rw [primera,leeGrande]
  · rw [resto (by omega) u,leeChica]

theorem cuarentaDos (h : Expansion v a) (s : Seguridad a) (g : Expansion o marca) :
    (v &&& o)=0 ↔ ∀ r, 1≤r → r≤42 → Pasa a r := by
  rw [descompone]
  simp only [normal g cotas]
  constructor
  · intro hh r l u
    exact (lectura h s l u).mp (hh _)
  · intro hh j
    by_cases e : marca j=0
    · rw [e,Nat.and_zero]
    rcases cubre e with rfl|⟨r,l,u,rfl⟩
    · exact inicio h s.arranque
    · exact (lectura h s l u).mpr (hh _ l u)

#print axioms cotas
#print axioms cubre
#print axioms inicio
#print axioms lectura
#print axioms cuarentaDos
end E25.Ventanas
