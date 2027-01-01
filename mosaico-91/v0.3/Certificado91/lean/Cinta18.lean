import Fichas17

/-!
Etapa 18. Transductores síncronos para una máquina de cinta.
La primera columna transmite una marca permanente en el argumento Bool
de la instrucción. El barrido puede adivinar un giro hacia la izquierda.
La casilla siguiente debe confirmarlo antes de terminar.
-/
namespace E18.Cinta
open E17.Fichas
inductive Dir where | fija | der | izq deriving DecidableEq

structure Motor (S Γ : Type) where
  inicio : S
  acepta : S
  dato : Bool → Γ
  blanco : Γ
  instr : Bool → S → Γ → Option (S × Γ × Dir)

inductive C (S Γ : Type) where
  | libre (g : Γ)
  | cabeza (s : S) (g : Γ)
  deriving DecidableEq

inductive K (S : Type) where
  | lee | borde | relleno
  | antes | hecho | derecha (s : S) | izquierda (s : S)
  deriving DecidableEq

variable {S Γ : Type} (M : Motor S Γ)
abbrev cola (gs : List Γ) : List (C S Γ) := gs.map C.libre

/-- Una sola instrucción de cinta en ancho fijo.
El argumento i es verdadero en la primera casilla de toda la cinta.
El mismo contexto sin cabeza se conserva fuera del bloque reescrito. -/
inductive Paso : Bool → List (C S Γ) → List (C S Γ) → Prop where
  | copia {i g xs ys} : Paso false xs ys → Paso i (.libre g::xs) (.libre g::ys)
  | fija {i s t g h gs} : M.instr i s g = some (t,h,.fija) →
      Paso i (.cabeza s g::cola gs) (.cabeza t h::cola gs)
  | der {i s t g h f gs} : M.instr i s g = some (t,h,.der) →
      Paso i (.cabeza s g::.libre f::cola gs) (.libre h::.cabeza t f::cola gs)
  | izq {i s t g h f gs} : M.instr false s g = some (t,h,.izq) →
      Paso i (.libre f::.cabeza s g::cola gs) (.cabeza t f::.libre h::cola gs)

def Acepta : C S Γ → Prop
  | .cabeza s _ => s = M.acepta
  | .libre _ => False

inductive Corre : List (C S Γ) → Prop where
  | fin {x xs} : Acepta M x → Corre (x::xs)
  | paso {xs ys} : Paso M true xs ys → Corre ys → Corre xs

/-- Transductor de paso. Una letra consumida y una producida por transición. -/
inductive P (i : Bool) : K S → C S Γ → K S → C S Γ → Prop where
  | antes {g} : P i .antes (.libre g) .antes (.libre g)
  | hecho {g} : P i .hecho (.libre g) .hecho (.libre g)
  | fija {s t g h} : M.instr i s g = some (t,h,.fija) →
      P i .antes (.cabeza s g) .hecho (.cabeza t h)
  | der {s t g h} : M.instr i s g = some (t,h,.der) →
      P i .antes (.cabeza s g) (.derecha t) (.libre h)
  | recibe {t g} : P i (.derecha t) (.libre g) .hecho (.cabeza t g)
  | adivina {t g} : P i .antes (.libre g) (.izquierda t) (.cabeza t g)
  | izq {s t g h} : M.instr i s g = some (t,h,.izq) →
      P i (.izquierda t) (.cabeza s g) .hecho (.libre h)

/-- Transductor de copia. El estado borde compromete al último uno.
Solo se llega a relleno tras consumir un cero de orden superior. -/
inductive B : K S → Bool → K S → Γ → Prop where
  | dato {b} : B .lee b .lee (M.dato b)
  | ultimo : B .lee true .borde (M.dato true)
  | blanco : B .borde false .relleno M.blanco
  | otro : B .relleno false .relleno M.blanco

def tabla : Tabla (C S Γ) (K S) where
  iniC b q y := ∃ g, B M .lee b q g ∧ y = .cabeza M.inicio g
  sigC q b r y := ∃ g, B M q b r g ∧ y = .libre g
  iniP := P M true .antes
  sigP := P M false
  final p q := match p with
    | .copia => q = .relleno
    | .paso => q = .hecho
  acepta := Acepta M

def Resto (i : Bool) : K S → List (C S Γ) → List (C S Γ) → Prop
  | .antes,xs,ys => Paso M i xs ys
  | .hecho,xs,ys => ∃ gs : List Γ, xs=cola gs ∧ ys=cola gs
  | .derecha t,xs,ys => ∃ g gs, xs=.libre g::cola gs ∧ ys=.cabeza t g::cola gs
  | .izquierda t,xs,ys => ∃ s g h gs, M.instr i s g=some (t,h,.izq) ∧
      xs=.cabeza s g::cola gs ∧ ys=.libre h::cola gs
  | _,_,_ => False

variable {M} {i b : Bool} {q r : K S} {x y : C S Γ} {xs ys : List (C S Γ)}

theorem arma (a : P M i q x r y) (c : Resto M false r xs ys) :
    Resto M i q (x::xs) (y::ys) := by
  cases a with
  | antes => exact Paso.copia c
  | @hecho g =>
    obtain ⟨gs,rfl,rfl⟩ := c
    exact ⟨g::gs,rfl,rfl⟩
  | fija h =>
    obtain ⟨gs,rfl,rfl⟩ := c
    exact Paso.fija h
  | der h =>
    obtain ⟨g,gs,rfl,rfl⟩ := c
    exact Paso.der h
  | @recibe _ g =>
    obtain ⟨gs,rfl,rfl⟩ := c
    exact ⟨g,gs,rfl,rfl⟩
  | adivina =>
    obtain ⟨s,g,h,gs,a,rfl,rfl⟩ := c
    exact Paso.izq a
  | @izq s _ g h a =>
    obtain ⟨gs,rfl,rfl⟩ := c
    exact ⟨s,g,h,gs,a,rfl,rfl⟩

theorem decPaso (a : Tira (tabla M) .paso q (xs.map V.letra) .hecho ys) :
    Resto M false q xs ys := by
  induction xs generalizing q ys with
  | nil =>
    cases a
    exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at a
    cases a with
    | cons h tail =>
      cases h with
      | paso e => exact arma e (ih tail)

theorem prefijo (a : P M false q x r y)
    (t : Tira (tabla M) .paso r (xs.map V.letra) .hecho ys) :
    Tira (tabla M) .paso q ((x::xs).map V.letra) .hecho (y::ys) :=
  .cons (.paso a) t

theorem duplica (M : Motor S Γ) (gs : List Γ) :
    Tira (tabla M) .paso .hecho ((cola gs).map V.letra) .hecho (cola gs) := by
  induction gs with
  | nil => exact .nil _
  | cons g gs ih => exact prefijo .hecho ih

theorem codPaso (a : Paso M i xs ys) :
    ∃ x' xs' y' ys' r', xs=x'::xs' ∧ ys=y'::ys' ∧ P M i .antes x' r' y' ∧
      Tira (tabla M) .paso r' (xs'.map V.letra) .hecho ys' := by
  induction a with
  | @copia _ g xs ys _ ih =>
    obtain ⟨x,xs',y,ys',r,rfl,rfl,p,t⟩ := ih
    exact ⟨_,_,_,_,_,rfl,rfl,.antes,prefijo p t⟩
  | fija h => exact ⟨_,_,_,_,_,rfl,rfl,.fija h,duplica M _⟩
  | der h => exact ⟨_,_,_,_,_,rfl,rfl,.der h,prefijo .recibe (duplica M _)⟩
  | izq h => exact ⟨_,_,_,_,_,rfl,rfl,.adivina,prefijo (.izq h) (duplica M _)⟩

theorem computa_iff : Computa (tabla M) x xs ↔ Corre M (x::xs) := by
  constructor
  · intro h
    induction h with
    | fin a => exact .fin a
    | paso p t f _ ih =>
      change _ = K.hecho at f
      subst_vars
      exact .paso (arma p (decPaso t)) ih
  · have aux {zs} (h : Corre M zs) :
        ∀ a as, zs=a::as → Computa (tabla M) a as := by
      induction h with
      | fin h => rintro _ _ e; cases e; exact .fin h
      | paso p _ ih =>
        obtain ⟨a,as,b,bs,r,rfl,rfl,e,t⟩ := codPaso p
        rintro _ _ w
        cases w
        exact .paso e t rfl (ih b bs rfl)
    exact fun h => aux h x xs rfl

/-- Descripción independiente de la copia. Un último uno, seguidos
de k+1 ceros que representan blancos, sin alterar los ceros iniciales. -/
def palabra (ps : List Bool) (k : Nat) := ps ++ true :: List.replicate (k+1) false
def datos (M : Motor S Γ) (ps : List Bool) (k : Nat) :=
  ps.map M.dato ++ M.dato true :: List.replicate (k+1) M.blanco
def inicia (M : Motor S Γ) : List Γ → List (C S Γ)
  | [] => []
  | g::gs => .cabeza M.inicio g :: cola gs

def Formato (M : Motor S Γ) : K S → List Bool → List Γ → Prop
  | .lee,bs,gs => ∃ ps k, bs=palabra ps k ∧ gs=datos M ps k
  | .borde,bs,gs => ∃ k, bs=List.replicate (k+1) false ∧ gs=List.replicate (k+1) M.blanco
  | .relleno,bs,gs => ∃ k, bs=List.replicate k false ∧ gs=List.replicate k M.blanco
  | _,_,_ => False

variable {bs ps : List Bool} {g : Γ} {gs : List Γ}

theorem extiende (e : B M q b r g) (f : Formato M r bs gs) :
    Formato M q (b::bs) (g::gs) := by
  cases e with
  | dato =>
    obtain ⟨ps,k,rfl,rfl⟩ := f
    exact ⟨b::ps,k,rfl,rfl⟩
  | ultimo =>
    obtain ⟨k,rfl,rfl⟩ := f
    exact ⟨[],k,rfl,rfl⟩
  | blanco =>
    obtain ⟨k,rfl,rfl⟩ := f
    exact ⟨k, List.replicate_succ.symm, List.replicate_succ.symm⟩
  | otro =>
    obtain ⟨k,rfl,rfl⟩ := f
    exact ⟨k+1, List.replicate_succ.symm, List.replicate_succ.symm⟩

theorem decCopia (t : Tira (tabla M) .copia q (bs.map V.semilla) .relleno xs) :
    ∃ gs, xs=cola gs ∧ Formato M q bs gs := by
  induction bs generalizing q xs with
  | nil =>
    cases t
    exact ⟨[],rfl,0,rfl,rfl⟩
  | cons b bs ih =>
    rw [List.map_cons] at t
    cases t with
    | cons e t =>
      cases e with
      | copia h =>
        obtain ⟨g,h,rfl⟩ := h
        obtain ⟨gs,rfl,f⟩ := ih t
        exact ⟨g::gs,rfl,extiende h f⟩

def Carga (M : Motor S Γ) (q : K S) (bs : List Bool) (gs : List Γ) : Prop :=
  Tira (tabla M) .copia q (bs.map V.semilla) .relleno (cola gs)

theorem pon (h : B M q b r g) (t : Carga M r bs gs) :
    Carga M q (b::bs) (g::gs) :=
  Tira.cons (.copia ⟨g,h,rfl⟩) t

theorem llena (M : Motor S Γ) (k : Nat) :
    Carga M .relleno (List.replicate k false) (List.replicate k M.blanco) := by
  induction k with
  | zero => exact Tira.nil _
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact pon .otro ih

theorem codCopia (M : Motor S Γ) (ps : List Bool) (k : Nat) :
    Carga M .lee (palabra ps k) (datos M ps k) := by
  induction ps with
  | nil =>
    simp only [palabra,datos,List.map_nil,List.nil_append,List.replicate_succ]
    exact pon .ultimo (pon .blanco (llena M k))
  | cons b ps ih => exact pon .dato ih

def Admite (M : Motor S Γ) (ps : List Bool) (k : Nat) :=
  Corre M (inicia M (datos M ps k))

theorem lee_iff :
    Lee (tabla M) b bs ↔ ∃ ps k, b::bs=palabra ps k ∧ Admite M ps k := by
  constructor
  · rintro ⟨q,y,r,ys,⟨g,e,rfl⟩,t,h,c⟩
    change r = .relleno at h
    subst r
    obtain ⟨gs,rfl,f⟩ := decCopia t
    have f' : Formato M .lee (b::bs) (g::gs) := extiende e f
    obtain ⟨ps,k,h1,h2⟩ := f'
    refine ⟨ps,k,h1,?_⟩
    rw [Admite,←h2]
    exact computa_iff.mp c
  · rintro ⟨ps,k,h1,h2⟩
    have cp := codCopia M ps k
    rw [←h1] at cp
    unfold Admite at h2
    cases hd : datos M ps k with
    | nil =>
      rw [hd] at h2
      cases h2 with
      | paso p => cases p
    | cons g gs =>
      rw [hd] at cp h2
      unfold Carga at cp
      rw [List.map_cons] at cp
      cases cp with
      | cons e t =>
        cases e with
        | copia p =>
          obtain ⟨g',a,eq⟩ := p
          cases eq
          exact ⟨_,_,_,_,⟨g,a,rfl⟩,t,rfl,computa_iff.mpr h2⟩

def Techo (M : Motor S Γ) (bs : List Bool) :=
  bs ≠ [] ∧ Plano (tabla M) (bs.map V.semilla)

theorem techo_iff :
    Techo M bs ↔ ∃ ps k, bs=palabra ps k ∧ Admite M ps k := by
  cases bs with
  | nil => simp [Techo,palabra]
  | cons b bs => simp only [Techo,List.cons_ne_nil,ne_eq,not_false_eq_true,true_and,
      List.map_cons,planoBits_iff,lee_iff]

theorem origen {a : V (C S Γ)} {as : List (V (C S Γ))} :
    (a≠.cero ∧ Plano (tabla M) (a::as)) ↔
      ∃ ps k, a::as=(palabra ps k).map V.semilla ∧ Admite M ps k := by
  rw [origen_iff]
  constructor
  · rintro ⟨b,bs,rfl,rfl,h⟩
    obtain ⟨ps,k,e,h⟩ := lee_iff.mp h
    exact ⟨ps,k,by rw [←e,List.map_cons],h⟩
  · rintro ⟨ps,k,e,h⟩
    have q : ∃ b bs, b::bs=palabra ps k := by
      cases ps with
      | nil => exact ⟨_,_,rfl⟩
      | cons _ _ => exact ⟨_,_,rfl⟩
    obtain ⟨b,bs,u⟩ := q
    rw [←u,List.map_cons] at e
    exact ⟨b,bs,(List.cons.inj e).1,(List.cons.inj e).2,lee_iff.mpr ⟨ps,k,u,h⟩⟩

theorem alargaPaso (a : Paso M i xs ys) (ts : List Γ) :
    Paso M i (xs ++ cola ts) (ys ++ cola ts) := by
  induction a with
  | copia _ ih => exact .copia ih
  | @fija i s t g h gs p =>
    simpa [cola] using (Paso.fija (i:=i) (M:=M) (gs:=gs++ts) p)
  | @der i s t g h f gs p =>
    simpa [cola] using (Paso.der (i:=i) (M:=M) (f:=f) (gs:=gs++ts) p)
  | @izq i s t g h f gs p =>
    simpa [cola] using (Paso.izq (i:=i) (M:=M) (f:=f) (gs:=gs++ts) p)

theorem alarga (h : Corre M xs) (ts : List Γ) : Corre M (xs ++ cola ts) := by
  induction h with
  | fin a => exact .fin a
  | paso a _ ih => exact .paso (alargaPaso a ts) ih

theorem suficiente {k l : Nat} (h : Admite M ps k) (le : k ≤ l) :
    Admite M ps l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  have ext : datos M ps (k+m) = datos M ps k ++ List.replicate m M.blanco := by
    simp [datos,show k+m+1=k+1+m by omega ]
  unfold Admite
  rw [ext]
  have ini : ∀ t, inicia M (datos M ps k ++ t) = inicia M (datos M ps k) ++ cola t := by
    intro t
    cases ps <;> simp [datos,inicia,cola]
  rw [ini]
  exact alarga h _

theorem arbitrario {k : Nat} (h : Admite M ps k) :
    ∀ w ≥ ps.length+k+2, ∃ bs : List Bool, bs.length=w ∧ Techo M bs ∧
      bs=palabra ps (w-ps.length-2) := by
  intro w hw
  refine ⟨_,?_,techo_iff.mpr ⟨ps,w-ps.length-2,rfl,suficiente h (by omega)⟩,rfl⟩
  simp [palabra]
  omega

#print axioms decPaso
#print axioms codPaso
#print axioms computa_iff
#print axioms decCopia
#print axioms codCopia
#print axioms lee_iff
#print axioms techo_iff
#print axioms origen
#print axioms suficiente
#print axioms arbitrario
end E18.Cinta
