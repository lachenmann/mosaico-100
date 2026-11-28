import H2Operacion

namespace H2.Banco40
open H2.FilaE H2.FichasE H2.BitsE H2.Escaner H2.Operacion
set_option maxHeartbeats 0
set_option maxRecDepth 16384

inductive Banco where
  | inicial (x : Bloque) (resto : List Bloque)
  | posterior (x : Bloque) (antes : List Bloque) (t : Bloque) (despues : List Bloque)

def cabeza : Banco → Bloque
  | .inicial x _ | .posterior x .. => x
def cola : Banco → List Bloque
  | .inicial _ xs => xs
  | .posterior _ pre x post => pre++x::post
def reg : Banco → Nat
  | .inicial .. => 0
  | .posterior _ xs .. => xs.length+1
def banco (a : Banco) := cabeza a :: cola a
def norte (a : Banco) := normales (cabeza a).2 ++ bandas (cola a)

def operacion (m : Fin 3) (xs : List Bool) : Option (List Bool) :=
  if m=0 then sube xs else if m=1 then baja xs else if ceros xs then some xs else none

theorem efecto (m : Fin 3) (xs : List Bool) : cruza (modo m) xs = operacion m xs := by
  have h : m=0 ∨ m=1 ∨ m=2 := by decide +revert
  rcases h with rfl|rfl|rfl
  · exact suma xs
  · exact resta xs
  · exact cero xs

def actualiza (m : Fin 3) (dst : Nat) : Banco → Option (List Nat)
  | .inicial x post => (operacion m (x.1::x.2)).map (fun ys => cabBits dst ys ++ bandas post)
  | .posterior x pre t post => (operacion m (t.1::t.2)).map (fun ys =>
      cabBits dst (x.1::x.2) ++ bandas pre ++ otroBits ys ++ bandas post)

theorem accionCorrecta (m : Fin 3) (dst : Nat) (a : Banco) (h : (banco a).length=40) :
    accion m (reg a) dst (cabeza a).1 (norte a)=actualiza m dst a := by
  cases a with
  | inicial x post => simpa only [efecto,cabeza,cola,norte,reg,actualiza] using primero m dst x post
  | posterior x pre t post =>
    simp [banco,cabeza,cola] at h
    simpa only [efecto,cabeza,cola,norte,reg,actualiza] using H2.Operacion.posterior m dst x t pre post (by omega)

def objetivo (pc : Fin 213) : Nat := match H100.Interprete.programa pc with
  | some (.inc r _) | some (.dec r ..) => r
  | _ => 0

theorem acotado (pc : Fin 213) : objetivo pc<40 := by decide +revert

theorem separa (rs : List Bloque) (j : Nat) (h : j<rs.length) :
    ∃ pre t post, rs=pre++t::post ∧ pre.length=j := by
  induction rs generalizing j with
  | nil => simp at h
  | cons x rs ih =>
    cases j with
    | zero => exact ⟨[],x,rs,rfl,rfl⟩
    | succ j =>
      obtain ⟨pre,t,post,hr,hl⟩ := ih j (by simpa using h)
      exact ⟨x::pre,t,post,congrArg (x::·) hr,congrArg (·+1) hl⟩

theorem ubica (pc : Fin 213) (rs : List Bloque) (h : rs.length=40) :
    ∃ a, banco a=rs ∧ reg a=objetivo pc := by
  have lim := acotado pc
  cases rs with
  | nil => simp at h
  | cons x rs =>
    cases hr : objetivo pc with
    | zero => exact ⟨.inicial x rs,rfl,rfl⟩
    | succ j =>
      obtain ⟨pre,t,post,hh,hl⟩ := separa rs j (by simp at h; omega)
      exact ⟨.posterior x pre t post,congrArg (x::·) hh.symm,congrArg (·+1) hl⟩

def siguiente (pc : Fin 213) (a : Banco) (ys : List Nat) : Prop :=
  match H100.Interprete.programa pc with
  | some (.inc _ j) => actualiza 0 j a=some ys
  | some (.dec _ z j) => actualiza 2 z a=some ys ∨ actualiza 1 j a=some ys
  | some (.salta j) => ys=(5+2*j+(cabeza a).1.toNat)::norte a
  | some .acepta => ys=0::((norte a).map (fun _ => 0))
  | _ => False

private theorem noVacio (a : Banco) (h : (banco a).length=40) : norte a≠[] := by
  have hc : (cola a).length=39 := by simpa [banco] using h
  cases hh : cola a with
  | nil => simp [hh] at hc
  | cons t ts => simp [norte,hh,bandas,marcado]

theorem fila40 (pc : Fin 213) (a : Banco) (h : (banco a).length=40) (hr : reg a=objetivo pc)
    (ys : List Nat) :
    Lee (fun f => f∈literal) 0 ((5+2*pc.val+(cabeza a).1.toNat)::norte a) ys ↔ siguiente pc a ys := by
  have hc (n : Nat) (hn : n∈norte a) : 0<n ∧ n≤4 := by
    rcases List.mem_append.mp hn with hl|hh
    · exact norteNormal _ _ hl
    · exact norteBanda _ _ hh
  rw [pasoInterprete _ _ _ _ (noVacio a h) hc]
  unfold siguiente instruccion
  cases hp : H100.Interprete.programa pc with
  | none => rfl
  | some op =>
    cases op with
    | inc r j =>
      have he : reg a=r := by simpa [objetivo,hp] using hr
      simp only [←he,accionCorrecta _ _ a h]
    | dec r z j =>
      have he : reg a=r := by simpa [objetivo,hp] using hr
      simp only [←he,accionCorrecta _ _ a h]
    | _ => rfl

#print axioms ubica
#print axioms accionCorrecta
#print axioms fila40
end H2.Banco40
