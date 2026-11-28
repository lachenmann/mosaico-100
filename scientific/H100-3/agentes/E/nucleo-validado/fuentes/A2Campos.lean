import REGDigitos

namespace H2.Campos
open H11.Balance (pack)
open H11.REGDigitos (digito)

abbrev Monomio := Nat × Nat

def valor (D : Nat) (xs : List Monomio) : Nat :=
  (xs.map (fun t => t.2*D^t.1)).sum

def coef (i : Nat) (xs : List Monomio) : Nat :=
  (xs.map (fun t => if i=t.1 then t.2 else 0)).sum

private theorem packNulo (b n : Nat) : pack b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pack] using congrArg (b*·) ih

theorem monomio (D n k c : Nat) (lim : k<n) :
    pack D n (fun i => if i=k then c else 0) = c*D^k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [pack,packNulo]
    | succ k =>
      simp only [pack,Nat.zero_ne_add_one,ite_false,Nat.zero_add,
        Nat.add_right_cancel_iff]
      rw [ih k (by omega),Nat.pow_succ]
      ac_rfl

theorem empaqueta (D n : Nat) (xs : List Monomio) (lim : ∀ t ∈ xs, t.1<n) :
    pack D n (fun i => coef i xs) = valor D xs := by
  induction xs with
  | nil => simp [valor,coef,packNulo]
  | cons t xs ih =>
    rcases t with ⟨k,c⟩
    have h0 : k<n := lim (k,c) (by simp)
    have hxs := ih (fun t ht => lim t (by simp [ht]))
    change pack D n (fun i => (if i=k then c else 0)+coef i xs)=c*D^k+valor D xs
    rw [H11.Balance.suma,monomio D n k c h0,hxs]

theorem leeCampo (D n : Nat) (xs : List Monomio) (hD : 0<D)
    (grado : ∀ t ∈ xs, t.1<n) (cota : ∀ i, i<n → coef i xs<D)
    (k : Nat) (hk : k<n) : digito D (valor D xs) k=coef k xs := by
  rw [←empaqueta D n xs grado]
  exact H11.REGDigitos.cifraPack D n _ hD cota k hk

theorem rangoPalabra (D n : Nat) (xs : List Monomio) (hD : 0<D)
    (grado : ∀ t ∈ xs, t.1<n) (cota : ∀ i, i<n → coef i xs<D) :
    valor D xs < D^n := by
  rw [←empaqueta D n xs grado]
  exact H11.REGDigitos.rangoPack D n _ hD cota

def fila (q t l : Nat) (f : Nat → Nat) : List Monomio :=
  (List.range q).map (fun j => (l+(t-j),f j))

private theorem coefAppend (k : Nat) (xs ys : List Monomio) :
    coef k (xs++ys)=coef k xs+coef k ys := by simp [coef,List.map_append,List.sum_append]

private theorem valorAppend (D : Nat) (xs ys : List Monomio) :
    valor D (xs++ys)=valor D xs+valor D ys := by simp [valor,List.map_append,List.sum_append]

theorem unaFila (q t l k : Nat) (f : Nat → Nat) (rango : ∀ j, j<q → j≤t) :
    coef k (fila q t l f) =
      if k≤l+t ∧ l+t-k<q then f (l+t-k) else 0 := by
  induction q with
  | zero => simp [coef,fila]
  | succ q ih =>
    have paso := ih (fun j hj => rango j (by omega))
    have maxj := rango q (by omega)
    simp only [fila,List.range_succ,List.map_append,List.map_cons,List.map_nil] at paso ⊢
    rw [coefAppend,paso]
    simp only [coef,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases eq : k=l+(t-q)
    · simp [eq,show l+t-(l+(t-q))=q by omega,show l+(t-q)≤l+t by omega]
    · by_cases a : k≤l+t
      · have b : l+t-k≠q := by omega
        have cond : (l+t-k<q+1) ↔ l+t-k<q := by omega
        simp [eq,a,cond]
      · simp [eq,a]

def filas (q t : Nat) (f : Nat → Nat) (ls : List Nat) : List Monomio :=
  ls.flatMap (fun l => fila q t l f)

theorem centro (q t : Nat) (f : Nat → Nat) (ls : List Nat)
    (rango : ∀ j, j<q → j≤t) (indices : ∀ l ∈ ls, l<q) :
    coef t (filas q t f ls) = (ls.map f).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl := indices l (by simp)
    change coef t (fila q t l f ++ filas q t f ls)=f l+(ls.map f).sum
    rw [coefAppend,unaFila _ _ _ _ _ rango,ih (fun j hj => indices _ (by simp [hj]))]
    simp [hl]

theorem cotaFilas (q t k M : Nat) (f : Nat → Nat) (ls : List Nat)
    (rango : ∀ j, j<q → j≤t) (lim : ∀ j, j<q → f j≤M) :
    coef k (filas q t f ls) ≤ ls.length*M := by
  induction ls with
  | nil => simp [filas,coef]
  | cons l ls ih =>
    change coef k (fila q t l f ++ filas q t f ls) ≤ (ls.length+1)*M
    rw [coefAppend,unaFila _ _ _ _ _ rango,Nat.add_mul,Nat.one_mul]
    split
    · rename_i h
      have := lim _ h.2
      omega
    · omega

theorem tablaEsProducto (D q t : Nat) (f : Nat → Nat) (ls : List Nat) :
    valor D (filas q t f ls) = (ls.map (fun l => D^l)).sum * valor D (fila q t 0 f) := by
  have una (l : Nat) : valor D (fila q t l f) = D^l * valor D (fila q t 0 f) := by
    induction q with
    | zero => simp [valor,fila]
    | succ q ih =>
      simp only [fila,List.range_succ,List.map_append,List.map_cons,List.map_nil] at ih ⊢
      rw [valorAppend,valorAppend,ih,Nat.mul_add]
      congr 1
      simp only [valor,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add,
        Nat.pow_add]
      ac_rfl
  induction ls with
  | nil => simp [filas,valor]
  | cons l ls ih =>
    change valor D (fila q t l f ++ filas q t f ls)=
      (D^l+(ls.map (fun l => D^l)).sum)*valor D (fila q t 0 f)
    rw [valorAppend,ih,una,Nat.add_mul]

#print axioms leeCampo
#print axioms tablaEsProducto
#print axioms centro
#print axioms cotaFilas

/-- Rango de exponentes de cada banda, incluso con selecciones múltiples. -/
theorem gradoBanda (q t : Nat) (f : Nat → Nat) (ls : List Nat)
    (rango : ∀ j, j<q → j≤t) (inds : ∀ j ∈ ls, j<q) (z : Monomio)
    (hz : z ∈ filas q t f ls) : z.1+q>t ∧ z.1<t+q := by
  obtain ⟨l,hl,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have h1 := inds l hl
  have h2 := List.mem_range.mp hj
  have h3 := rango j h2
  change l+(t-j)+q>t ∧ l+(t-j)<t+q
  omega

private theorem coefNulo (k : Nat) (xs : List Monomio) (h : ∀ z∈xs, z.1≠k) :
    coef k xs=0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z (by simp)
    have tail := ih (fun z hz => h z (by simp [hz]))
    change (if k=z.1 then z.2 else 0)+coef k zs=0
    simp [Ne.symm hz,tail]

theorem fueraBanda (q t k : Nat) (f : Nat → Nat) (ls : List Nat)
    (rango : ∀ j, j<q → j≤t) (inds : ∀ j ∈ ls, j<q)
    (fuera : k+q≤t ∨ t+q≤k) : coef k (filas q t f ls)=0 := by
  apply coefNulo
  intro z hz
  have band := gradoBanda q t f ls rango inds z hz
  omega

/-- La contribución de dos bandas que reciben términos del sitio precedente
    y superior, más un posible color superior. Funciones de peso por tipo. -/
def sitio (q : Nat) (o e n s : Nat → Nat) (actual previo arriba : List Nat)
    (techo : Nat) : List Monomio :=
  filas q (q-1) (fun _ => 1) actual ++
  filas q (3*q-1) o actual ++ filas q (3*q-1) e previo ++
  filas q (5*q-1) n actual ++ filas q (5*q-1) s arriba ++ [(5*q-1,techo)]

theorem centrosSitio (q : Nat) (hq : 0<q) (o e n s : Nat → Nat)
    (x y z : List Nat) (u : Nat)
    (ix : ∀ j ∈ x, j<q) (iy : ∀ j ∈ y, j<q) (iz : ∀ j ∈ z, j<q) :
    let m := sitio q o e n s x y z u
    coef (q-1) m = x.length ∧
    coef (3*q-1) m = (x.map o).sum+(y.map e).sum ∧
    coef (5*q-1) m = (x.map n).sum+(z.map s).sum+u := by
  have r0 (j : Nat) (h : j<q) : j≤q-1 := by omega
  have r1 (j : Nat) (h : j<q) : j≤3*q-1 := by omega
  have r2 (j : Nat) (h : j<q) : j≤5*q-1 := by omega
  simp only [sitio,coefAppend]
  rw [centro _ _ _ _ r0 ix,centro _ _ _ _ r1 ix,centro _ _ _ _ r1 iy,
      centro _ _ _ _ r2 ix,centro _ _ _ _ r2 iz]
  rw [fueraBanda _ _ _ _ _ r1 ix (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r1 iy (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r2 ix (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r2 iz (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r0 ix (Or.inr (by omega)),
      fueraBanda _ _ _ _ _ r2 ix (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r2 iz (Or.inl (by omega)),
      fueraBanda _ _ _ _ _ r0 ix (Or.inr (by omega)),
      fueraBanda _ _ _ _ _ r1 ix (Or.inr (by omega)),
      fueraBanda _ _ _ _ _ r1 iy (Or.inr (by omega))]
  simp [coef,show q-1≠5*q-1 by omega,show 3*q-1≠5*q-1 by omega,Nat.add_assoc]
  clear ix
  induction x with
  | nil => rfl
  | cons h xs ih => simp [ih,Nat.add_comm]

#print axioms centrosSitio

end H2.Campos
