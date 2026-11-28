import Fuente

namespace H22.Componentes
open H11.Fuente

inductive Restr where
  | suma (x y z : Nat)
  | prod (x y z : Nat)
  | igual (x y : Nat)
  | fijo (x : Nat) (k : Int)
  | pos (x : Nat)

def Cumple (v : Nat → Int) : Restr → Prop
  | .suma a b c => v a+v b=v c
  | .prod a b c => v a*v b=v c
  | .igual a b => v a=v b
  | .fijo a k => v a=k
  | .pos a => 0<v a

def Local (color : Nat → Bool) : Restr → Prop
  | .suma a b c | .prod a b c => color a=color b ∧ color a=color c
  | .igual a b => color a=color b
  | _ => True

def Mezcla (k : Nat → Bool) (v u : Nat → Int) (x : Nat) := if k x then v x else u x

theorem junta (r : Restr) (k : Nat → Bool) (hr : Local k r) (v u : Nat → Int)
    (hv : Cumple v r) (hu : Cumple u r) : Cumple (Mezcla k v u) r := by
  cases r <;> simp_all [Local,Cumple,Mezcla] <;> grind

def Admite (rs : List Restr) (e p : Nat) := ∃ v : Nat → Int,
  v 0=(e:Int) ∧ v 1=(p:Int) ∧ ∀ r ∈ rs, Cumple v r

theorem cruce {rs : List Restr} {k : Nat → Bool} (iz : k 0=true) (de : k 1=false)
    (locales : ∀ r ∈ rs, Local k r) {e p f q : Nat} (a : Admite rs e p) (b : Admite rs f q) :
    Admite rs e q := by
  obtain ⟨v,e0,_,lv⟩ := a
  obtain ⟨u,_,q1,lu⟩ := b
  exact ⟨Mezcla k v u,by simpa [Mezcla,iz] using e0,by simpa [Mezcla,de] using q1,
    fun r hr => junta r k (locales r hr) v u (lv r hr) (lu r hr)⟩

private def uno : List Instruccion := [.inc 0 1,.out 0 2,.halt]
private def dos : List Instruccion := [.inc 0 1,.out 0 0]
private def b1 := actualiza inicial.r 0 1
private def b2 := actualiza b1 0 2
private theorem emiteUno : Emite 501196 1 :=
  ⟨uno,⟨1,b1⟩,⟨2,b1⟩,by decide,.sigue .inicio (by rfl),by rfl⟩
private theorem emiteDos : Emite 29880 2 := by
  have s1 : Alcanza dos ⟨1,b1⟩ := .sigue .inicio (by rfl)
  have s2 : Alcanza dos ⟨0,b1⟩ := .sigue s1 (by rfl)
  have s3 : Alcanza dos ⟨1,b2⟩ := .sigue s2 (by rfl)
  exact ⟨dos,_,_,by decide,s3,show paso dos ⟨1,b2⟩=some (⟨0,b2⟩,some 2) by rfl⟩

private theorem alcanzados {s : Config} (h : Alcanza uno s) :
    s=inicial ∨ s=⟨1,b1⟩ ∨ s=⟨2,b1⟩ := by
  induction h with
  | inicio => exact Or.inl rfl
  | sigue _ st ih =>
    rcases ih with rfl|rfl|rfl <;> simp [uno,paso,inicial,actualiza,b1] at st <;> grind [b1,inicial]

private theorem noDos : ¬ Emite 501196 2 := by
  rintro ⟨pg,s,t,hp,hs,st⟩
  have d : decodifica 501196=some uno := by decide
  rw [d] at hp
  cases hp
  rcases alcanzados hs with rfl|rfl|rfl <;> simp [paso,uno,b1,actualiza,inicial] at st

theorem conexionNecesaria (rs : List Restr) (k : Nat → Bool) (iz : k 0=true) (de : k 1=false)
    (acepta1 : Admite rs 501196 1) (acepta2 : Admite rs 29880 2)
    (correcto : Admite rs 501196 2 → Emite 501196 2) : ¬ ∀ r ∈ rs, Local k r := by
  intro todos
  exact noDos (correcto (cruce iz de todos acepta1 acepta2))

theorem necesariaDeUniversal (rs : List Restr)
    (U : ∀ e p : Nat, 0<e → 0<p → (Emite e p ↔ Admite rs e p))
    (k : Nat → Bool) (iz : k 0=true) (de : k 1=false) : ¬ ∀ r ∈ rs, Local k r :=
  conexionNecesaria rs k iz de ((U _ _ (by decide) (by decide)).mp emiteUno)
    ((U _ _ (by decide) (by decide)).mp emiteDos) ((U _ _ (by decide) (by decide)).mpr)

#print axioms cruce
#print axioms necesariaDeUniversal
end H22.Componentes
