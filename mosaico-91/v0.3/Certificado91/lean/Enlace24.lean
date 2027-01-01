import Color24
namespace E24.Enlace
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Control E24.Color
variable {A Q T : Type}

noncomputable def alarma (z d : T) (b : T) : Nat := by
  classical
  exact if d=z then (if b=z then 0 else 1) else (if b=d then 1 else 0)
theorem fondo (z d : T) : alarma z d z=0 := by
  classical
  by_cases h : d=z
  · simp [alarma,h]
  · simp [alarma,h,Ne.symm h]
theorem diferente (z d b : T) (h : alarma z d d%2=alarma z d b%2) : d=b := by
  classical
  apply Classical.byContradiction
  intro hn
  by_cases ht : d=z
  · subst d
    simp [alarma,Ne.symm hn] at h
  · simp [alarma,ht,Ne.symm hn] at h

def muestra (p : Banco A Q) (i : Nat) :=
  if i=0 then 0 else ord (D p) p.n (i-1)

def color (p : Banco A Q) (k : Nat) (z : T) (u v : Nat → T) (x y : Nat) :=
  ∀ i≤p.n, let t := alarma z (u (muestra p i))
           bit p k (t ∘ u) x = bit p k (t ∘ v) y

def pruebas (p : Banco A Q) (k x y z : Nat) :=
  Control.valida p k x ∧
  color p k H.cero (codigo p).o (codigo p).e x y ∧
  color p k V.cero (codigo p).n (codigo p).s x z

variable {p : Banco A Q} {k x y z : Nat}

theorem todas (hx : (codigo p).valida x)
    {u : Nat → T} (hs : ∀ b, u (sem (D p) p.n b)=u 0) :
    ∃ i≤p.n, u (muestra p i)=u x := by
  obtain ⟨t,g⟩ := hx
  cases g with
  | cero => exact ⟨0,by omega,rfl⟩
  | sem b => exact ⟨0,by omega,(hs b).symm⟩
  | @ord i _ hi _ _ => exact ⟨i+1,by omega,by simp [muestra]⟩

theorem compara (h : Datos p k) (hx : (codigo p).valida x) (hy : (codigo p).valida y)
    {d : T} {u v : Nat → T} (hu : u 0=d) (hv : v 0=d)
    (hs : ∀ b, u (sem (D p) p.n b)=u 0) :
    color p k d u v x y ↔ u x=v y := by
  have hh (t : T) : (alarma d t ∘ u) 0=0 := by simp [hu,fondo]
  have gg (t : T) : (alarma d t ∘ v) 0=0 := by simp [hv,fondo]
  constructor
  · intro he
    obtain ⟨i,hi,ei⟩ := todas hx hs
    have ht := he i hi
    dsimp only at ht
    rw [leeBit h (hh _) hx,leeBit h (gg _) hy,ei] at ht
    exact diferente d _ _ ht
  · intro e i _
    dsimp only
    rw [leeBit h (hh _) hx,leeBit h (gg _) hy]
    simp [e]

theorem sentido (h : Datos p k) (hx : parte (codigo p).K x)
    (hy : (codigo p).valida y) (hz : (codigo p).valida z) :
    pruebas p k x y z ↔ (codigo p).valida x ∧
     (codigo p).o x=(codigo p).e y ∧ (codigo p).n x=(codigo p).s z := by
  have ho (b : Bool) : (codigo p).o (sem (D p) p.n b)=(codigo p).o 0 := by
    have hp := (lectura (p:=p) h.hd (.sem b)).1
    change (lee p _).1=H.cero
    rw [hp];rfl
  have hn (b : Bool) : (codigo p).n (sem (D p) p.n b)=(codigo p).n 0 := by
    have hp := (lectura (p:=p) h.hd (.sem b)).1
    change (lee p _).2.1=V.cero
    rw [hp];rfl
  rw [pruebas,coincide h hx]
  constructor
  · rintro ⟨g,i,j⟩
    exact ⟨g,(compara (v:=(codigo p).e) (u:=(codigo p).o) h g hy rfl rfl ho).mp i,(compara (v:=(codigo p).s) (u:=(codigo p).n) h g hz rfl rfl hn).mp j⟩
  · rintro ⟨g,i,j⟩
    exact ⟨g,(compara (v:=(codigo p).e) (u:=(codigo p).o) h g hy rfl rfl ho).mpr i,(compara (v:=(codigo p).s) (u:=(codigo p).n) h g hz rfl rfl hn).mpr j⟩

open E23.Bordes E23.Puerto E22.Selector

def Empaque (r : Pesos) (j : Nat) : Prop :=
  ∀ {u v t}, parte (clave r).K u → (clave r).valida v → (clave r).valida t →
    ((localiza (clave r) u v t &&& O r)=0 ↔ pruebas (banco r) j u v t)

theorem datos {r : Pesos} (h : Rango r) (hn : r.n=524287) :
    Datos (banco r) 524286 where
  hd := Nat.le_trans (by decide : 8≤2^17) (Nat.pow_le_pow_right (by decide) h.ha)
  hn := hn
  hk := hn
  hueco := E21.Conteo.cantidad.symm ▸ (by decide : 277757<524286)

theorem centro {r : Pesos} (h : Rango r) (hn : r.n=524287) :
    Centro (clave r) (O r) ↔ Empaque r 524286 := by
  have hh := datos h hn
  constructor
  · exact fun hc _ _ _ hu hv ht => (hc hu hv ht).trans (sentido hh hu hv ht).symm
  · exact fun hc _ _ _ hu hv ht => (hc hu hv ht).trans (sentido hh hu hv ht)

#print axioms diferente
#print axioms compara
#print axioms sentido
#print axioms datos
#print axioms centro
end E24.Enlace
