import Sub23
namespace E23.Fiel
open E17.Fichas E22.Selector E22.Cifras E23.Sub
variable {A Q : Type}

structure Banco (A Q : Type) where
  a : Nat
  n : Nat
  L : List (Pieza A Q)
  U : Nat
  E : Nat
  S : Nat
  theta : Nat

def D (p : Banco A Q) := 2^p.a
def vacia : Pieza A Q := (.cero,.cero,.cero,.cero)
def semilla (b : Bool) : Pieza A Q := (.cero,.cero,.cero,.semilla b)
inductive Pone (p : Banco A Q) : Nat → Pieza A Q → Prop where
  | cero : Pone p 0 vacia
  | sem (b : Bool) : Pone p (Sub.sem (D p) p.n b) (semilla b)
  | ord {i t} : i<p.n → p.L[i]?=some t → t.2.1≠.cero →
      Pone p (Sub.ord (D p) p.n i) t

def lee (p : Banco A Q) (u : Nat) : Pieza A Q :=
  let x := K (D p) p.n-u
  if u=0 then vacia
  else if x=2 then semilla true
  else if x=4 then semilla false
  else p.L[(Nat.log2 x)/p.a-1]?.getD vacia

def codigo (p : Banco A Q) : Codigo A Q where
  K := K (D p) p.n
  U := p.U
  E := p.E
  S := p.S
  theta := p.theta
  valida u := ∃ t, Pone p u t
  o u := (lee p u).1
  n u := (lee p u).2.1
  e u := (lee p u).2.2.1
  s u := (lee p u).2.2.2

def Exacta (L : List (Pieza A Q)) (T : Tabla A Q) :=
 ∀ o e n s, (o,n,e,s)∈L ↔ Regla T o n e s
variable {p : Banco A Q} {T : Tabla A Q} {u : Nat} {t : Pieza A Q}

theorem lectura (h : 8≤D p) (h₀ : Pone p u t) :
    lee p u=t ∧ parte (K (D p) p.n) u ∧ u<K (D p) p.n := by
  cases h₀ with
  | cero =>
    exact ⟨by simp [lee],cero,by unfold K;omega⟩
  | sem b =>
    obtain ⟨s,r,e,g⟩ := origen h (a:=p.a) rfl p.n b
    refine ⟨?_,s,r⟩
    simp only [lee,ite_eq_right (Nat.ne_of_gt g),e]
    cases b <;> rfl
  | @ord i t hi ht _ =>
    obtain ⟨s,r,e,g⟩ := ficha h (a:=p.a) rfl hi
    have k : 8≤D p^(i+1) :=
      Nat.le_trans h (by rw [Nat.pow_succ];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    refine ⟨?_,s,r⟩
    simp only [lee,ite_eq_right (Nat.ne_of_gt g),e,ite_eq_right (show D p^(i+1)≠2 by omega),
      ite_eq_right (show D p^(i+1)≠4 by omega)]
    rw [indice (D:=D p) (a:=p.a) rfl h i,ht]
    rfl

theorem correcta (ex : Exacta p.L T) (h : Pone p u t) :
    Regla T t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  cases h with
  | cero => exact .vacia
  | sem b => exact .origen b
  | ord _ ht _ => exact (ex _ _ _ _).mp (List.mem_of_getElem? ht)

theorem completa (ex : Exacta p.L T) (hl : p.L.length≤p.n)
    {o n e s} (h : Regla T o n e s) : ∃ u, Pone p u (o,n,e,s) := by
  by_cases hn : n=.cero
  · subst n
    cases h with
    | vacia => exact ⟨_,.cero⟩
    | origen b => exact ⟨_,.sem b⟩
    | sigue b => cases b
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((ex _ _ _ _).mpr h)
  exact ⟨_,.ord (Nat.lt_of_lt_of_le hi hl) ((List.getElem?_eq_getElem hi).trans (congrArg some he)) hn⟩

theorem origenUnico (h : Pone p u t)
    (hn : t.2.1=.cero) (hs : t.2.2.2=.cero) : u=0 := by
  cases h with
  | cero => rfl
  | sem b => contradiction
  | ord _ _ e => contradiction

theorem semillaUnica (hd : 8≤D p) (ex : Exacta p.L T) (h : Pone p u t)
    {b : Bool} (hs : t.2.2.2=.semilla b) : K (D p) p.n-u=resto b := by
  cases h with
  | cero => contradiction
  | sem i =>
    have e : i=b := V.semilla.inj hs
    subst i
    exact (origen hd (a:=p.a) rfl p.n b).2.2.1
  | @ord i t hi ht hn =>
    obtain ⟨o,n,e,s⟩ := t
    change s=.semilla b at hs
    subst s
    have r := (ex _ _ _ _).mp (List.mem_of_getElem? ht)
    cases r
    exact False.elim (hn rfl)

theorem construye (hd : 8≤D p) (ex : Exacta p.L T) (hl : p.L.length≤p.n)
    (hk : K (D p) p.n≤p.theta) (ht : 16≤p.theta) : Fiel (codigo p) T where
  umbral := ht
  pequena := hk
  impar := by
    have := base hd (a:=p.a) rfl (n:=p.n)
    change K (D p) p.n%2=1
    omega
  vacia := ⟨_,.cero⟩
  o0 := rfl
  e0 := rfl
  n0 := rfl
  s0 := rfl
  sub := by rintro _ ⟨t,h⟩;exact (lectura hd h).2.1
  propia := by rintro _ ⟨t,h⟩;exact (lectura hd h).2.2
  nula := by
    rintro u ⟨t,h⟩ hn hs
    simp only [codigo,(lectura hd h).1] at hn hs
    exact origenUnico h hn hs
  semilla := by
    rintro u b ⟨t,h⟩ hs
    simp only [codigo,(lectura hd h).1] at hs
    exact semillaUnica hd ex h hs
  regla := by
    rintro u ⟨t,h⟩
    simp only [codigo,(lectura hd h).1]
    exact correcta ex h
  existe := by
    intro o n e s h
    obtain ⟨u,k⟩ := completa ex hl h
    refine ⟨u,⟨_,k⟩,?_⟩
    simp only [codigo,(lectura hd k).1,and_self]

#print axioms lectura
#print axioms correcta
#print axioms completa
#print axioms semillaUnica
#print axioms construye
end E23.Fiel
