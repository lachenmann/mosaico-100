import Listado18
namespace E21.Dispersa
open E18.Cinta E17.Fichas
variable {S G : Type} (M : Motor S G)
abbrev Arista (S G : Type) := K S × C S G × K S × C S G
abbrev Ficha (S G : Type) := Pieza (C S G) (K S)

def real (i : Bool) (s : S) (g : G) : List (Arista S G) :=
  match M.instr i s g with
  | some (t,h,.fija) => [(.antes,.cabeza s g,.hecho,.cabeza t h)]
  | some (t,h,.der) => [(.antes,.cabeza s g,.derecha t,.libre h)]
  | some (t,h,.izq) => [(.izquierda t,.cabeza s g,.hecho,.libre h)]
  | none => []

def bloque (i : Bool) (s : S) (g : G) : List (Arista S G) :=
  (.derecha s,.libre g,.hecho,.cabeza s g)::
  (.antes,.libre g,.izquierda s,.cabeza s g)::real M i s g

def aristas (ss : List S) (gs : List G) (i : Bool) : List (Arista S G) :=
  gs.map (fun g => (.antes,.libre g,.antes,.libre g)) ++
  gs.map (fun g => (.hecho,.libre g,.hecho,.libre g)) ++
  ss.flatMap (fun s => gs.flatMap (bloque M i s))

variable {ss : List S} {gs : List G}
theorem paso {i : Bool} (hs : ∀ s, s∈ss) (hg : ∀ g, g∈gs)
    {q x r y} (h : P M i q x r y) : (q,x,r,y) ∈ aristas M ss gs i := by
  unfold aristas
  have hb (s : S) (g : G) (a : Arista S G) (ha : a∈bloque M i s g) :
      a∈ss.flatMap (fun t => gs.flatMap (bloque M i t)) :=
    List.mem_flatMap.mpr ⟨s,hs _,List.mem_flatMap.mpr ⟨g,hg _,ha⟩⟩
  cases h with
  | @antes g => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨g,hg _,rfl⟩))))
  | @hecho g => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨g,hg _,rfl⟩))))
  | @fija s t g u e | @der s t g u e | @izq s t g u e =>
    exact List.mem_append.mpr (.inr (hb s g _ (by simp [bloque,real,e])))
  | @recibe s g | @adivina s g =>
    exact List.mem_append.mpr (.inr (hb s g _ (by simp [bloque])))

def primeras : List (Ficha S G) :=
  [(.cero,.cero,.cero,.cero),
   (.cero,.cero,.cero,.semilla false),
   (.cero,.cero,.cero,.semilla true),
   (.cero,.semilla false,.lee .copia .lee,.marca (.cabeza M.inicio (M.dato false))),
   (.cero,.semilla true,.lee .copia .lee,.marca (.cabeza M.inicio (M.dato true))),
   (.cero,.semilla true,.lee .copia .borde,.marca (.cabeza M.inicio (M.dato true))),
   (.lee .copia .lee,.semilla false,.lee .copia .lee,.letra (.libre (M.dato false))),
   (.lee .copia .lee,.semilla true,.lee .copia .lee,.letra (.libre (M.dato true))),
   (.lee .copia .lee,.semilla true,.lee .copia .borde,.letra (.libre (M.dato true))),
   (.lee .copia .borde,.semilla false,.lee .copia .relleno,.letra (.libre M.blanco)),
   (.lee .copia .relleno,.semilla false,.lee .copia .relleno,.letra (.libre M.blanco))]

def finales (S : Type) : List (H (K S)) := [.lee .copia .relleno,.lee .paso .hecho]
def cierres (S : Type) : List (H (K S)) := [.cero,.borra]

def arranca (l : H (K S)) : Arista S G → List (Ficha S G)
  | (.antes,x,r,y) => [(l,.marca x,.lee .paso r,.marca y)]
  | _ => []

def avanza : Arista S G → Ficha S G
  | (q,x,r,y) => (.lee .paso q,.letra x,.lee .paso r,.letra y)

def posibles (ss : List S) (gs : List G) :=
  primeras M ++
  (finales S).flatMap (fun l => (aristas M ss gs true).flatMap (arranca l)) ++
  (aristas M ss gs false).map avanza ++
  (finales S).flatMap (fun l => gs.flatMap fun g => (cierres S).map fun h =>
    (l,.marca (.cabeza M.acepta g),h,.cero)) ++
  (E18.Listado.letras ss gs).flatMap (fun x => (cierres S).map fun h =>
    (.borra,.letra x,h,.cero))

theorem enFin {p r} (h : (tabla M).final p r) : H.lee p r ∈ finales S := by
  cases p <;> simp [tabla] at h <;> subst r <;> simp [finales]

theorem enCierre {h : H (K S)} (z : h=.cero ∨ h=.borra) : h∈cierres S := by
  rcases z with rfl|rfl <;> simp [cierres]

theorem cubre (hs : ∀ s, s∈ss) (hg : ∀ g, g∈gs)
    {o n e u} (h : Regla (tabla M) o n e u) : (o,n,e,u)∈posibles M ss gs := by
  simp only [posibles,List.mem_append]
  cases h with
  | vacia => exact .inl (.inl (.inl (.inl (by simp [primeras]))))
  | origen b =>
    exact .inl (.inl (.inl (.inl (by cases b <;> simp [primeras]))))
  | copia a =>
    obtain ⟨g,t,rfl⟩ := a
    left;left;left;left
    cases t with
    | dato => rename_i b; cases b <;> simp [primeras]
    | ultimo => simp [primeras]
  | @paso p r x q y f a =>
    left;left;left;right
    exact List.mem_flatMap.mpr ⟨_,enFin M f,List.mem_flatMap.mpr
      ⟨_,paso M hs hg a,by simp [arranca]⟩⟩
  | sigue h =>
    cases h with
    | copia a =>
      obtain ⟨g,t,rfl⟩ := a
      left;left;left;left
      cases t with
      | dato => rename_i b; cases b <;> simp [primeras]
      | _ => simp [primeras]
    | paso a =>
      left;left;right
      exact List.mem_map.mpr ⟨_,paso M hs hg a,rfl⟩
  | @borraIni p r x h f a z =>
    left;right
    cases x with
    | libre => exact False.elim a
    | cabeza s g =>
      change s=M.acepta at a
      subst s
      exact List.mem_flatMap.mpr ⟨_,enFin M f,List.mem_flatMap.mpr
        ⟨g,hg _,List.mem_map.mpr ⟨_,enCierre z,rfl⟩⟩⟩
  | @borraSig x h z =>
    right
    have hx : x∈E18.Listado.letras ss gs := by
      cases x <;> simp [E18.Listado.letras,hs,hg]
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨_,enCierre z,rfl⟩⟩

variable [DecidableEq S] [DecidableEq G]
def lista (ss : List S) (gs : List G) :=
  (posibles M ss gs).filter fun (o,n,e,u) => E18.Listado.prueba M o n e u

theorem fiel (hs : ∀ s, s∈ss) (hg : ∀ g, g∈gs)
    (o e : H (K S)) (n u : V (C S G)) :
    (o,n,e,u)∈lista M ss gs ↔ Regla (tabla M) o n e u := by
  rw [lista,List.mem_filter,E18.Listado.prueba_iff]
  exact ⟨And.right,fun h => ⟨cubre M hs hg h,h⟩⟩

#print axioms paso
#print axioms cubre
#print axioms fiel
end E21.Dispersa
