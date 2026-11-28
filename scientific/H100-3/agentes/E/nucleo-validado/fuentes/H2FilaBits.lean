import H2BloqueBits
import H2Fichas

namespace H2.FilaE
open H2.BitsE H2.FichasE

theorem memCasillas (w n : Nat) (xs : List (Nat × Nat)) (f : Ficha) :
    f ∈ casillas w n xs ↔ f.oeste=w ∧ f.norte=n ∧ (f.este,f.sur) ∈ xs := by
  constructor
  · intro h
    obtain ⟨⟨e,s⟩,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl,hp⟩
  · rintro ⟨hw,hn,hp⟩
    apply List.mem_map.mpr
    exact ⟨_,hp,by cases f; simp_all⟩

theorem interiorFisico (w e n s : Nat) (hw : 0<w ∧ w≤122) (hn : 0<n ∧ n≤4) :
    (⟨w,e,n,s⟩ : Ficha) ∈ literal ↔ (e,s) ∈ interior w n := by
  rw [corresponde,esperadas,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
      have he := (memCasillas _ _ _ _).mp hk
      exact False.elim ((Nat.ne_of_gt hw.1) he.1)
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hk
      obtain ⟨hw,hn,h⟩ := (memCasillas _ _ _ _).mp hj
      simpa only [←hw,←hn] using h
  · intro h
    right
    apply List.mem_flatMap.mpr
    refine ⟨w-1,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨n-1,List.mem_range.mpr (by omega),?_⟩
    rw [show w-1+1=w by omega,show n-1+1=n by omega]
    exact (memCasillas _ _ _ _).mpr ⟨rfl,rfl,h⟩

theorem cabeceraFisica (e pc b s : Nat) (hp : pc<213) (hb : b<2) :
    (⟨0,e,5+(2*pc+b),s⟩ : Ficha) ∈ literal ↔ (e,s) ∈ cabecera (5+(2*pc+b)) := by
  rw [corresponde,esperadas,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
      obtain ⟨_,hn,h⟩ := (memCasillas _ _ _ _).mp hk
      simpa only [←hn] using h
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
      obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hj
      have he := (memCasillas _ _ _ _).mp hk
      have h0 : 0=j+1 := he.1
      omega
  · intro h
    left
    apply List.mem_flatMap.mpr
    exact ⟨2*pc+b,List.mem_range.mpr (by omega),(memCasillas _ _ _ _).mpr ⟨rfl,rfl,h⟩⟩

inductive Estado where | copia | acarreo | prestamo | cero
  deriving DecidableEq

def estado : Estado → Nat
  | .copia => 1 | .acarreo => 2 | .prestamo => 3 | .cero => 4

def paso : Estado → Bool → Option (Estado × Bool)
  | .copia,b => some (.copia,b)
  | .acarreo,false => some (.copia,true)
  | .acarreo,true => some (.acarreo,false)
  | .prestamo,true => some (.copia,false)
  | .prestamo,false => some (.prestamo,true)
  | .cero,false => some (.cero,false)
  | .cero,true => none

theorem ordinaria (q : Estado) (b : Bool) :
    interior (estado q) (1+b.toNat) =
    match paso q b with
    | none => []
    | some (h,v) => frontera (estado h) (1+v.toNat) := by
  cases q <;> cases b <;> rfl

def cruza : Estado → List Bool → Option (List Bool)
  | .copia,[] | .cero,[] => some []
  | _,[] => none
  | q,b::xs => match paso q b with
    | none => none
    | some (r,c) => ante c (cruza r xs)

theorem copia (xs : List Bool) : cruza .copia xs = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [cruza,paso,ih,ante]

theorem suma (xs : List Bool) : cruza .acarreo xs = sube xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [cruza,paso,sube,ih,copia,ante]

theorem resta (xs : List Bool) : cruza .prestamo xs = baja xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [cruza,paso,baja,ih,copia,ante]

theorem cero (xs : List Bool) : cruza .cero xs = if ceros xs then some xs else none := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> cases hc : ceros xs <;> simp [cruza,paso,ceros,ante,ih,hc]

theorem esperaBit (m : Fin 3) (r : Fin 39) (b : Bool) :
    interior (espera m (r.val+1)) (1+b.toNat) =
      [(espera m (r.val+1),1+b.toNat)] := by decide +revert
theorem esperaMarca (m : Fin 3) (r : Fin 38) (b : Bool) :
    interior (espera m (r.val+2)) (3+b.toNat) =
      [(espera m (r.val+1),3+b.toNat)] := by decide +revert
theorem entraRegistro (m : Fin 3) (b : Bool) :
    interior (espera m 1) (3+b.toNat) =
    match digito m b.toNat with
    | none => []
    | some (v,h) => frontera h (3+v) := by decide +revert
theorem alFinal (b : Bool) :
    interior 2 (3+b.toNat)=[] ∧ interior 3 (3+b.toNat)=[] ∧
    interior 4 (3+b.toNat)=frontera 1 (3+b.toNat) := by cases b <;> decide
theorem barrido (n : Fin 4) : interior 5 (n.val+1)=[(5,0),(0,0)] := by decide +revert
theorem terminales (b : Bool) :
    cabecera (5+2*211+b.toNat) = [(5,0),(0,0)] ∧ cabecera (5+2*212+b.toNat)=[] := by
  cases b <;> decide

theorem color (q r : Estado) (b c : Bool) :
    (⟨estado q,estado r,1+b.toNat,1+c.toNat⟩ : Ficha) ∈ literal ↔
    paso q b = some (r,c) := by
  apply (interiorFisico _ _ _ _ (by cases q <;> decide) (by cases b <;> decide)).trans
  cases q <;> cases r <;> cases b <;> cases c <;> decide

theorem cierra (q : Estado) (b c : Bool) :
    (⟨estado q,0,1+b.toNat,1+c.toNat⟩ : Ficha) ∈ literal ↔
    (paso q b = some (.copia,c) ∨ paso q b = some (.cero,c)) := by
  apply (interiorFisico _ _ _ _ (by cases q <;> decide) (by cases b <;> decide)).trans
  cases q <;> cases b <;> cases c <;> decide

/-- Tramo de colores ordinarios, tras seleccionar el primer registro. El último
    estado admite cierre; cierra certifica su conversión en un borde físico cero. -/
inductive Tramo : Estado → List Bool → List Bool → Prop where
  | listo (q : Estado) (fin : q=.copia ∨ q=.cero) : Tramo q [] []
  | bit {q r b c xs ys}
      (ficha : (⟨estado q,estado r,1+b.toNat,1+c.toNat⟩ : Ficha) ∈ literal)
      (cola : Tramo r xs ys) : Tramo q (b::xs) (c::ys)

theorem tramo_iff (q : Estado) (xs ys : List Bool) : Tramo q xs ys ↔ cruza q xs=some ys := by
  constructor
  · intro h
    induction h with
    | listo q hf => rcases hf with rfl|rfl <;> rfl
    | bit ht hcola ih => simp [cruza,(color _ _ _ _).mp ht,ih,ante]
  · intro h
    induction xs generalizing q ys with
    | nil =>
      cases q <;> simp [cruza] at h <;> subst ys <;> exact .listo _ (by decide)
    | cons b xs ih =>
      cases hp : paso q b with
      | none => simp [cruza,hp] at h
      | some rc =>
        obtain ⟨r,c⟩ := rc
        cases he : cruza r xs with
        | none => simp [cruza,hp,he,ante] at h
        | some yy =>
          simp [cruza,hp,he,ante] at h
          subst ys
          exact .bit ((color _ _ _ _).mpr hp) (ih r yy he)

theorem incrementoFisico (xs ys : List Bool) : Tramo .acarreo xs ys ↔
    xs.length=ys.length ∧ numero ys=numero xs+1 := by
  rw [tramo_iff,suma,sube_iff]
theorem decrementoFisico (xs ys : List Bool) : Tramo .prestamo xs ys ↔
    xs.length=ys.length ∧ numero xs=numero ys+1 := by
  rw [tramo_iff,resta,baja_iff]
theorem ceroFisico (xs ys : List Bool) : Tramo .cero xs ys ↔ numero xs=0 ∧ xs=ys := by
  rw [tramo_iff,cero]
  cases h : ceros xs
  · have hn : numero xs ≠ 0 := fun hz => by have := (ceros_iff xs).mpr hz; simp_all
    simp [hn]
  · have hz := (ceros_iff xs).mp h
    simp [hz]

/-- Concatenación con continuación horizontal estrictamente positiva. -/
inductive Cadena : Nat → List Nat → List Nat → Nat → Prop where
  | vacia (q : Nat) : Cadena q [] [] q
  | cons {q r z n s ns ss} (hr : 0<r) (t : (⟨q,r,n,s⟩ : Ficha) ∈ literal)
      (resto : Cadena r ns ss z) : Cadena q (n::ns) (s::ss) z

theorem concatena {a b c ns ss nt st} (x : Cadena a ns ss b) (y : Cadena b nt st c) :
    Cadena a (ns++nt) (ss++st) c := by
  induction x with
  | vacia => exact y
  | cons hr ht hc ih => exact .cons hr ht (ih y)

private theorem limitesEspera (m : Fin 3) (r : Nat) (hr : 1≤r ∧ r≤39) :
    0<espera m r ∧ espera m r≤122 := by
  have hm := m.isLt; unfold espera; omega

def normales (bs : List Bool) := bs.map (fun b => 1+b.toNat)
abbrev Bloque := Bool × List Bool
def marcado (x : Bloque) := (3+x.1.toNat)::normales x.2
def bandas (xs : List Bloque) := xs.flatMap marcado

theorem esperaPalabra (m : Fin 3) (r : Fin 39) (xs : List Bool) :
    Cadena (espera m (r.val+1)) (normales xs) (normales xs) (espera m (r.val+1)) := by
  induction xs with
  | nil => exact .vacia _
  | cons b xs ih =>
    have lr := limitesEspera m (r.val+1) (by have := r.isLt; omega)
    apply Cadena.cons lr.1 _ ih
    apply (interiorFisico _ _ _ _ lr (by cases b <;> decide)).mpr
    rw [esperaBit]; simp

theorem copiaPrevio (m : Fin 3) (r : Fin 38) (x : Bloque) :
    Cadena (espera m (r.val+2)) (marcado x) (marcado x) (espera m (r.val+1)) := by
  have hr := r.isLt
  have l1 := limitesEspera m (r.val+1) (by omega)
  have l2 := limitesEspera m (r.val+2) (by omega)
  apply Cadena.cons l1.1 _ (esperaPalabra m ⟨r.val,by omega⟩ x.2)
  apply (interiorFisico _ _ _ _ l2 (by cases x.1 <;> decide)).mpr
  rw [esperaMarca]; simp

theorem saltaRegistros (m : Fin 3) (r : Nat) (xs : List Bloque) (h : xs.length+r+1≤39) :
    Cadena (espera m (xs.length+r+1)) (bandas xs) (bandas xs) (espera m (r+1)) := by
  induction xs with
  | nil => simpa [bandas] using Cadena.vacia (espera m (r+1))
  | cons x xs ih =>
    simp only [List.length_cons] at h ⊢
    have a := copiaPrevio m ⟨xs.length+r,by omega⟩ x
    change Cadena (espera m (xs.length+r+2)) (marcado x) (marcado x)
      (espera m (xs.length+r+1)) at a
    rw [show xs.length+1+r+1=xs.length+r+2 by omega]
    exact concatena a (ih (by omega))

theorem copiaColores (xs : List Nat) (h : ∀ n ∈ xs, 0<n ∧ n≤4) :
    Cadena 1 xs xs 1 := by
  induction xs with
  | nil => exact .vacia _
  | cons n xs ih =>
    apply Cadena.cons (by decide : 0<1) _ (ih (fun k hk => h k (by simp [hk])))
    apply (interiorFisico _ _ _ _ (by decide) (h n (by simp))).mpr
    simp [interior,frontera]

theorem borraColores (xs : List Nat) (h : ∀ n ∈ xs, 0<n ∧ n≤4) :
    Cadena 5 xs (xs.map (fun _ => 0)) 5 := by
  induction xs with
  | nil => exact .vacia _
  | cons n xs ih =>
    apply Cadena.cons (by decide : 0<5) _ (ih (fun k hk => h k (by simp [hk])))
    apply (interiorFisico _ _ _ _ (by decide) (h n (by simp))).mpr
    simp [interior,frontera]

def autorizada (f : Ficha) : Prop :=
  (∃ k<426, f.oeste=0 ∧ f.norte=5+k ∧ (f.este,f.sur) ∈ cabecera f.norte) ∨
  (0<f.oeste ∧ f.oeste≤122 ∧ 0<f.norte ∧ f.norte≤4 ∧ (f.este,f.sur) ∈ interior f.oeste f.norte)

theorem fichaGlobal (f : Ficha) : f ∈ literal ↔ autorizada f := by
  rw [corresponde,esperadas,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
      obtain ⟨w,n,p⟩ := (memCasillas _ _ _ _).mp h
      exact Or.inl ⟨k,List.mem_range.mp hk,w,n,n ▸ p⟩
    · obtain ⟨w,hw,t⟩ := List.mem_flatMap.mp h
      obtain ⟨n,hn,t⟩ := List.mem_flatMap.mp t
      obtain ⟨hw',hn',t⟩ := (memCasillas _ _ _ _).mp t
      have a := List.mem_range.mp hw
      have b := List.mem_range.mp hn
      exact Or.inr ⟨by omega,by omega,by omega,by omega,hw' ▸ hn' ▸ t⟩
  · rintro (⟨k,hk,hw,hn,t⟩|⟨hw1,hw2,hn1,hn2,t⟩)
    · left
      apply List.mem_flatMap.mpr
      exact ⟨k,List.mem_range.mpr hk,(memCasillas _ _ _ _).mpr ⟨hw,hn,hn ▸ t⟩⟩
    · right
      apply List.mem_flatMap.mpr
      refine ⟨f.oeste-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨f.norte-1,List.mem_range.mpr (by omega),?_⟩
      apply (memCasillas _ _ _ _).mpr
      simpa [show f.oeste-1+1=f.oeste by omega,show f.norte-1+1=f.norte by omega] using t

inductive Lee (permitida : Ficha → Prop) : Nat → List Nat → List Nat → Prop where
  | borde : Lee permitida 0 [] []
  | paso {w e n s ns ss} (ficha : permitida ⟨w,e,n,s⟩) (cola : Lee permitida e ns ss) :
      Lee permitida w (n::ns) (s::ss)

theorem lecturaCompleta (w : Nat) (ns ss : List Nat) :
    Lee (fun f => f ∈ literal) w ns ss ↔ Lee autorizada w ns ss := by
  constructor
  · intro h
    induction h with
    | borde => exact .borde
    | paso t _ ih => exact .paso ((fichaGlobal _).mp t) ih
  · intro h
    induction h with
    | borde => exact .borde
    | paso t _ ih => exact .paso ((fichaGlobal _).mpr t) ih

#print axioms interiorFisico
#print axioms ordinaria
#print axioms suma
#print axioms resta
#print axioms cero
#print axioms esperaMarca
#print axioms entraRegistro
#print axioms terminales
#print axioms incrementoFisico
#print axioms decrementoFisico
#print axioms ceroFisico
#print axioms cabeceraFisica
#print axioms saltaRegistros
#print axioms borraColores
#print axioms lecturaCompleta
end H2.FilaE
