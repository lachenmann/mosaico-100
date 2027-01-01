import Std

/-!
# Barrido y costura de dos transductores síncronos
La fila de semillas se da como cola inicial. Cada ficha reemplaza la
cabeza de la cola por un símbolo añadido a la derecha. En particular
el extremo sur de la ficha i es el norte de la ficha i+w.
-/
namespace E17.Fichas

inductive Fase where | copia | paso
inductive V (A : Type) where
  | cero | semilla (b : Bool) | marca (a : A) | letra (a : A)
inductive H (Q : Type) where
  | cero | lee (p : Fase) (q : Q) | borra

/-- Los estados de los dos transductores están etiquetados por la fase. -/
structure Tabla (A Q : Type) where
  iniC : Bool → Q → A → Prop
  iniP : A → Q → A → Prop
  sigC : Q → Bool → Q → A → Prop
  sigP : Q → A → Q → A → Prop
  final : Fase → Q → Prop
  acepta : A → Prop

variable {A Q : Type} (T : Tabla A Q)

inductive Interior : Fase → Q → V A → Q → A → Prop where
  | copia {q b u z} : T.sigC q b u z → Interior .copia q (.semilla b) u z
  | paso {q x u z} : T.sigP q x u z → Interior .paso q (.letra x) u z

/-- Regla local en el orden oeste, norte, este, sur. -/
inductive Regla : H Q → V A → H Q → V A → Prop where
  | vacia : Regla .cero .cero .cero .cero
  | origen (b) : Regla .cero .cero .cero (.semilla b)
  | copia {b q y} : T.iniC b q y → Regla .cero (.semilla b) (.lee .copia q) (.marca y)
  | paso {p r x q y} : T.final p r → T.iniP x q y →
      Regla (.lee p r) (.marca x) (.lee .paso q) (.marca y)
  | sigue {p q x u z} : Interior T p q x u z → Regla (.lee p q) x (.lee p u) (.letra z)
  | borraIni {p r x h} : T.final p r → T.acepta x → (h = .cero ∨ h = .borra) →
      Regla (.lee p r) (.marca x) h .cero
  | borraSig {x h} : (h = .cero ∨ h = .borra) → Regla .borra (.letra x) h .cero

/-- Quedan n fichas. La última deja este cero y norte siguiente cero. -/
inductive Traza : Nat → H Q → List (V A) → Prop where
  | fin {xs} : Traza 0 .cero (.cero :: xs)
  | mas {n h x u z xs} : Regla T h x u z →
      Traza n u (xs ++ [z]) → Traza (n+1) h (x::xs)

/-- Semántica de la lectura simultánea de dos palabras después de la primera letra. -/
inductive Tira (p : Fase) : Q → List (V A) → Q → List A → Prop where
  | nil (q) : Tira p q [] q []
  | cons {q x u z xs r zs} : Interior T p q x u z →
      Tira p u xs r zs → Tira p q (x::xs) r (z::zs)

def cfg (x : A) (xs : List A) : List (V A) := .marca x :: xs.map V.letra

inductive Computa : A → List A → Prop where
  | fin {x xs} : T.acepta x → Computa x xs
  | paso {x xs q y r ys} : T.iniP x q y → Tira T .paso q (xs.map V.letra) r ys →
      T.final .paso r → Computa y ys → Computa x xs

def Lee (b : Bool) (bs : List Bool) : Prop :=
  ∃ q y r ys, T.iniC b q y ∧ Tira T .copia q (bs.map V.semilla) r ys ∧
      T.final .copia r ∧ Computa T y ys

def SinMarca (x : V A) : Prop := ∀ a, x ≠ .marca a

variable {T} {p : Fase} {q r : Q} {y : A} {n : Nat}

theorem costura {ys : List A} (h : Traza T n (.lee p q) (cfg y ys)) : T.final p q := by
  cases h with
  | mas f _ =>
    cases f with
    | paso h _ => exact h
    | borraIni h _ _ => exact h
    | sigue i => cases i

theorem barrido {xs : List (V A)} {ys : List A}
    (lim : ∀ x ∈ xs, SinMarca x)
    (h : Traza T n (.lee p q) (xs ++ cfg y ys)) :
    ∃ r zs k, Tira T p q xs r zs ∧ T.final p r ∧
      Traza T k (.lee p r) (cfg y (ys++zs)) ∧ n=xs.length+k := by
  induction xs generalizing n q ys with
  | nil =>
    simp only [List.nil_append] at h
    exact ⟨q,[],n,.nil q,costura h,by simpa using h,by simp⟩
  | cons x xs ih =>
    have hx := lim x (by simp)
    have hi : ∀ t ∈ xs, SinMarca t := fun t ht => lim t (by simp [ht])
    rw [List.cons_append] at h
    cases h with
    | @mas k' _ _ _ _ _ f h =>
      cases f with
      | paso => exact False.elim (hx _ rfl)
      | borraIni => exact False.elim (hx _ rfl)
      | @sigue _ _ _ u z i =>
        have h' : Traza T k' (.lee p u) (xs ++ cfg y (ys++[z])) := by
          simpa [cfg,List.append_assoc] using h
        obtain ⟨r,zs,k,a,b,c,d⟩ := ih hi h'
        exact ⟨r,z::zs,k,.cons i a,b,by simpa using c,by simp;omega⟩

theorem construir {xs : List (V A)} {ys zs : List A}
    (a : Tira T p q xs r zs) (h : Traza T n (.lee p r) (cfg y (ys++zs))) :
    Traza T (xs.length+n) (.lee p q) (xs ++ cfg y ys) := by
  induction a generalizing ys with
  | nil => simpa using h
  | @cons q x u z xs r zs i a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append]
    apply Traza.mas (.sigue i)
    have t : Traza T n (.lee p r) (cfg y ((ys++[z])++zs)) := by simpa using h
    simpa [cfg,List.append_assoc] using ih t

theorem decodifica {x : A} {xs : List A}
    (h : Traza T n (.lee p q) (cfg x xs)) : Computa T x xs := by
  induction n using Nat.strongRecOn generalizing x xs p q with
  | ind n ih =>
    cases h with
    | @mas m _ _ _ _ _ f h =>
      cases f with
      | borraIni _ fin _ => exact .fin fin
      | sigue i => cases i
      | @paso _ _ _ u y _ i =>
        have lim : ∀ t ∈ xs.map V.letra, SinMarca t := by
          intro t ht
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
          intro a e
          cases e
        have h' : Traza T m (.lee .paso u) (xs.map V.letra ++ cfg y []) := h
        obtain ⟨r,ys,k,ht,hf,hr,he⟩ := barrido lim h'
        exact .paso i ht hf (ih k (by omega) (xs:=ys) hr)

private theorem limpia (x : A) (xs : List A) (resto : List (V A)) :
    Traza T (xs.length+1) .borra (.letra x :: xs.map V.letra ++ (.cero::resto)) := by
  induction xs generalizing x resto with
  | nil => exact .mas (.borraSig (.inl rfl)) .fin
  | cons y ys ih =>
    rw [List.length_cons]
    apply Traza.mas (.borraSig (.inr rfl))
    simpa [List.append_assoc] using ih y (resto++[.cero])

theorem codifica {x : A} {xs : List A}
    (h : Computa T x xs) (hf : T.final p q) :
    ∃ n, Traza T n (.lee p q) (cfg x xs) := by
  induction h generalizing p q with
  | @fin x xs a =>
    cases xs with
    | nil => exact ⟨1,.mas (.borraIni hf a (.inl rfl)) .fin⟩
    | cons y ys =>
      exact ⟨_,.mas (.borraIni hf a (.inr rfl)) (limpia y ys [])⟩
  | @paso x xs u y r ys a b c _ ih =>
    obtain ⟨n,h⟩ := ih c
    have h' : Traza T n (.lee .paso r) (cfg y ([]++ys)) := h
    exact ⟨_,.mas (.paso hf a) (construir b h')⟩

theorem soloSemillas {xs : List (V A)} {ys : List A}
    (h : Tira T .copia q xs r ys) : ∃ bs : List Bool, xs=bs.map V.semilla := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons h _ ih =>
    cases h with
    | @copia _ b _ _ _ =>
      obtain ⟨bs,rfl⟩ := ih
      exact ⟨b::bs,rfl⟩

theorem sonido {b : Bool} {xs : List (V A)}
    (lim : ∀ t ∈ xs, SinMarca t) (h : Traza T n .cero (.semilla b::xs)) :
    ∃ bs : List Bool, xs=bs.map V.semilla ∧ Lee T b bs := by
  cases h with
  | @mas k _ _ _ _ _ f h =>
    cases f with
    | @copia _ u y i =>
      have h' : Traza T k (.lee .copia u) (xs ++ cfg y []) := h
      obtain ⟨r,ys,_,a,b',c,_⟩ := barrido lim h'
      obtain ⟨bs,rfl⟩ := soloSemillas a
      exact ⟨bs,rfl,u,y,r,ys,i,a,b',decodifica (xs:=ys) c⟩

theorem completo {b : Bool} {bs : List Bool} (h : Lee T b bs) :
    ∃ n, Traza T n .cero (.semilla b::bs.map V.semilla) := by
  obtain ⟨u,y,r,ys,i,a,hf,hc⟩ := h
  obtain ⟨n,h⟩ := codifica hc hf
  have h' : Traza T n (.lee .copia r) (cfg y ([]++ys)) := h
  exact ⟨_,.mas (.copia i) (construir a h')⟩

theorem costura_iff {b : Bool} {xs : List (V A)} (lim : ∀ t ∈ xs, SinMarca t) :
    (∃ n, Traza T n .cero (.semilla b::xs)) ↔
    ∃ bs : List Bool, xs=bs.map V.semilla ∧ Lee T b bs := by
  constructor
  · rintro ⟨_,h⟩
    exact sonido lim h
  · rintro ⟨_,rfl,h⟩
    exact completo h


/-- Dos palabras de colores verticales. El norte conserva su sufijo no leído.
    Un cons consume un norte y un sur sobre el mismo borde horizontal. -/
inductive Linea (U : Tabla A Q) : Nat → H Q → List (V A) → List (V A) → Prop where
  | fin {xs} : Linea U 0 .cero (.cero::xs) []
  | mas {h x u z xs zs n} : Regla U h x u z → Linea U n u xs zs →
      Linea U (n+1) h (x::xs) (z::zs)

theorem longitud {xs zs : List (V A)} {h : H Q}
    (p : Linea T n h xs zs) : zs.length = n := by
  induction p with
  | fin => rfl
  | mas _ _ ih => simp [ih]

theorem plana {xs : List (V A)} {h : H Q} (p : Traza T n h xs) :
    ∃ zs, Linea T n h (xs++zs) zs := by
  induction p with
  | fin => exact ⟨[],.fin⟩
  | @mas _ _ _ _ z _ f _ ih =>
    obtain ⟨zs,h⟩ := ih
    exact ⟨z::zs,.mas f (by simpa using h)⟩

theorem cola {xs zs : List (V A)} {h : H Q} (hn : xs ≠ [])
    (p : Linea T n h (xs++zs) zs) : Traza T n h xs := by
  induction n generalizing xs zs h with
  | zero =>
    have e : zs=[] := List.eq_nil_of_length_eq_zero (longitud p)
    subst zs
    rw [List.append_nil] at p
    cases p
    exact .fin
  | succ n ih =>
    match xs with
    | [] => contradiction
    | x::xs =>
      rw [List.cons_append] at p
      cases p with
      | @mas _ _ _ z _ zs _ f t =>
        exact .mas f (ih (xs:=xs++[z]) (zs:=zs) (by simp) (by simpa using t))

theorem techo {xs ys zs : List (V A)}
    (p : Linea T (xs.length+n) .cero (List.replicate xs.length .cero ++ ys) (xs++zs)) :
    (∀ x ∈ xs, SinMarca x) ∧ Linea T n .cero ys zs := by
  induction xs with
  | nil => simpa using p
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,List.replicate_succ,
        List.cons_append,List.cons_append] at p
    cases p with
    | mas f t =>
      cases f with
      | vacia | origen =>
        obtain ⟨h,e⟩ := ih t
        refine ⟨?_,e⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb'
        · intro a ho
          cases ho
        · exact h b hb'

theorem agrega {ys zs : List (V A)} (bs : List Bool)
    (p : Linea T n .cero ys zs) :
    Linea T (bs.length+n) .cero (List.replicate bs.length .cero ++ ys)
      (bs.map V.semilla ++ zs) := by
  induction bs with
  | nil => simpa using p
  | cons b bs ih =>
    rw [List.length_cons,Nat.succ_add,List.replicate_succ]
    exact .mas (.origen b) ih

/-- Las w primeras fichas vuelcan un techo xs, de longitud w. El norte
de la lista completa es w ceros seguidos de la totalidad de los sures.
La condición final se inspecciona en la posición N. -/
def Plano (U : Tabla A Q) (xs : List (V A)) :=
  ∃ n zs, Linea U (xs.length+n) .cero
    (List.replicate xs.length .cero ++ (xs++zs)) (xs++zs)

theorem plano_iff {b : Bool} {xs : List (V A)} :
    Plano T (.semilla b::xs) ↔ ∃ bs : List Bool, xs=bs.map V.semilla ∧ Lee T b bs := by
  constructor
  · rintro ⟨n,zs,p⟩
    obtain ⟨hi,h⟩ := techo (xs:=.semilla b::xs) (zs:=zs) (n:=n) p
    exact sonido (fun t ht => hi t (List.mem_cons_of_mem _ ht))
      (cola (xs:=.semilla b::xs) (by simp) h)
  · rintro ⟨bs,rfl,h⟩
    obtain ⟨n,q⟩ := completo h
    obtain ⟨zs,r⟩ := plana q
    exact ⟨n,zs,by simpa using agrega (b::bs) r⟩

theorem planoBits_iff {b : Bool} {bs : List Bool} :
    Plano T (.semilla b::bs.map V.semilla) ↔ Lee T b bs := by
  rw [plano_iff]
  constructor
  · rintro ⟨cs,eq,h⟩
    let f : V A → Bool := fun | .semilla i => i | _ => false
    have e : bs=cs := by
      simpa [List.map_map,Function.comp_def,f] using congrArg (List.map f) eq
    exact e.symm ▸ h
  · exact fun h => ⟨bs,rfl,h⟩

theorem origenSemilla {a : V A} {xs : List (V A)}
    (hne : a ≠ .cero) (h : Plano T (a::xs)) : ∃ b, a=.semilla b := by
  obtain ⟨n,zs,p⟩ := h
  rw [List.length_cons,Nat.succ_add,List.replicate_succ,
      List.cons_append,List.cons_append] at p
  cases p with
  | mas f _ =>
    cases f with
    | vacia => contradiction
    | origen b => exact ⟨b,rfl⟩

theorem origen_iff {a : V A} {xs : List (V A)} :
    (a ≠ .cero ∧ Plano T (a::xs)) ↔
      ∃ b bs, a=.semilla b ∧ xs=List.map V.semilla bs ∧ Lee T b bs := by
  constructor
  · rintro ⟨hne,h⟩
    obtain ⟨b,rfl⟩ := origenSemilla hne h
    obtain ⟨bs,e,hl⟩ := plano_iff.mp h
    exact ⟨b,bs,rfl,e,hl⟩
  · rintro ⟨b,bs,rfl,rfl,hl⟩
    exact ⟨by simp,planoBits_iff.mpr hl⟩

/- De alfabetos enumerados y una prueba local decidible a una lista finita. -/

abbrev Pieza (A Q : Type) := H Q × V A × H Q × V A

def verticales (as : List A) : List (V A) :=
  .cero :: .semilla false :: .semilla true :: (as.map V.marca ++ as.map V.letra)

def horizontales (qs : List Q) : List (H Q) :=
  .cero :: .borra :: (qs.map (H.lee .copia) ++ qs.map (H.lee .paso))

def candidatos (as : List A) (qs : List Q) : List (Pieza A Q) :=
  (horizontales qs).flatMap fun o => (verticales as).flatMap fun n =>
  (horizontales qs).flatMap fun e => (verticales as).map fun s => (o,n,e,s)

def verifica (U : Tabla A Q) (p : Pieza A Q) : Prop := Regla U p.1 p.2.1 p.2.2.1 p.2.2.2

def tablaFinita (U : Tabla A Q) [DecidablePred (verifica U)] (as : List A) (qs : List Q) :=
  (candidatos as qs).filter fun p => decide (verifica U p)

theorem finitud [DecidablePred (verifica T)] {as : List A} {qs : List Q}
    (ha : ∀ a, a ∈ as) (hq : ∀ q, q ∈ qs)
    (o e : H Q) (n s : V A) :
    (o,n,e,s) ∈ tablaFinita T as qs ↔ Regla T o n e s := by
  have hv (v : V A) : v ∈ verticales as := by
    cases v with
    | semilla b => cases b <;> simp [verticales]
    | _ => simp [verticales,ha]
  have hh (h : H Q) : h ∈ horizontales qs := by
    cases h with
    | lee p q => cases p <;> simp [horizontales,hq]
    | _ => simp [horizontales]
  have h : (o,n,e,s) ∈ candidatos as qs := by
    exact List.mem_flatMap.mpr ⟨o,hh o,List.mem_flatMap.mpr ⟨n,hv n,
      List.mem_flatMap.mpr ⟨e,hh e,List.mem_map.mpr ⟨s,hv s,rfl⟩⟩⟩⟩
  rw [tablaFinita,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun t => t.2,fun t => ⟨h,t⟩⟩

#print axioms finitud
#print axioms origen_iff
#print axioms barrido
#print axioms construir
#print axioms decodifica
#print axioms codifica
#print axioms costura_iff
#print axioms longitud
#print axioms plano_iff
#print axioms planoBits_iff
end E17.Fichas
