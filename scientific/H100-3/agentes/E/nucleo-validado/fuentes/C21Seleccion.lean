import C21Producto

namespace H21.Producto
open H11.Balance H11.REGDigitos H2.Campos H11.Bloques
set_option maxHeartbeats 2000000

def tipos (q : Nat) (f : Nat → Bool) := (List.range q).filter f
def mascara (D q : Nat) (f : Nat → Bool) := eleccion D (tipos q f)

theorem indTipos (q : Nat) (f : Nat → Bool) : Indices q (tipos q f) := by
  refine ⟨fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,?_⟩
  simpa [tipos] using List.length_filter_le f (List.range q)

theorem empacaTipos (D q : Nat) (f : Nat → Bool) :
    pack D q (fun j => (f j).toNat)=mascara D q f := by
  induction q with
  | zero => simp [pack,mascara,tipos,eleccion]
  | succ q ih =>
    have le := anexa D q ((f q).toNat) (fun j => (f j).toNat)
    have eq := extPack D (q+1) (ultimo q (fun j => (f j).toNat) (f q).toNat)
      (fun j => (f j).toNat) (by intro i _; by_cases h : i=q <;> simp [ultimo,h])
    rw [←eq,le,ih]
    cases hh : f q <;> simp [mascara,tipos,eleccion,List.range_succ,hh]

theorem mascaraMenor (D q : Nat) (hD : 1<D) (f : Nat → Bool) :
    mascara D q f<D^q := by
  rw [←empacaTipos]
  exact rangoPack _ _ _ (by omega) (fun i _ => by cases f i <;> simp <;> omega)

theorem mascaraCifra (D q : Nat) (hD : 1<D) (f : Nat → Bool) (j : Nat) (hj : j<q) :
    digito D (mascara D q f) j=(f j).toNat := by
  rw [←empacaTipos]
  exact cifraPack _ _ _ (by omega) (fun i _ => by cases f i <;> simp <;> omega) j hj

theorem subLocal (d q X : Nat) (hd : 1<2^d) (f : Nat → Bool) :
    X &&& mascara (2^d) q f=X ↔ ∃ g : Nat → Bool,
      (∀ j<q, g j=true → f j=true) ∧ X=mascara (2^d) q g := by
  let D := 2^d
  have hD := Nat.two_pow_pos d
  constructor
  · intro h
    have le : X≤mascara D q f := h ▸ (show X &&& mascara (2^d) q f≤mascara D q f from Nat.and_le_right)
    have hx : X<D^q := Nat.lt_of_le_of_lt le
      (mascaraMenor _ _ hd f)
    let g := fun j => decide (digito D X j=1)
    have loc (j : Nat) (hj : j<q) : digito D X j &&& (f j).toNat=digito D X j := by
      rw [←mascaraCifra D q hd f j hj,←cifraAnd,h]
    have val (j : Nat) (hj : j<q) : digito D X j=(g j).toNat := by
      have le : digito D X j≤(f j).toNat := (loc j hj) ▸ Nat.and_le_right
      cases ef : f j <;> simp [ef] at le <;> unfold g <;>
        by_cases e : digito D X j=1 <;> simp [e] <;> omega
    refine ⟨g,?_,?_⟩
    · intro j hj hg
      have h' := loc j hj
      have one : digito D X j=1 := of_decide_eq_true hg
      cases ef : f j <;> simp_all
    · rw [←reconstruye D q X hD hx,←empacaTipos]
      exact extPack _ _ _ _ val
  · rintro ⟨g,sub,rfl⟩
    rw [inclusion d q _ _ (mascaraMenor _ _ hd g)]
    intro i hi
    rw [mascaraCifra _ _ hd g i hi,mascaraCifra _ _ hd f i hi]
    have h := sub i hi
    cases eg : g i <;> cases ef : f i <;> simp_all

def permiso (D q R N : Nat) (f : Nat → Nat → Bool) :=
  pack R N (fun i => mascara D q (f i))

theorem seleccionGlobal (r d q N X : Nat) (hd : 1<2^d) (hr : (2^d)^q≤2^r)
    (f : Nat → Nat → Bool) :
    X &&& permiso (2^d) q (2^r) N f=X ↔ ∃ g : Nat → Nat → Bool,
      (∀ i<N, ∀ j<q, g i j=true → f i j=true) ∧ X=permiso (2^d) q (2^r) N g := by
  let R := 2^r
  let D := 2^d
  have hR := Nat.two_pow_pos r
  have lim (v : Nat → Bool) : mascara D q v<R := Nat.lt_of_lt_of_le (mascaraMenor _ _ hd _) hr
  have cap (v : Nat → Nat → Bool) : permiso D q R N v<R^N := rangoPack _ _ _ hR (fun i _ => lim (v i))
  have cif (v : Nat → Nat → Bool) (i : Nat) (hi : i<N) :
      digito R (permiso D q R N v) i=mascara D q (v i) :=
    cifraPack _ _ _ hR (fun j _ => lim (v j)) i hi
  constructor
  · intro h
    have le : X≤permiso D q R N f := h ▸ (show X &&& permiso D q R N f≤permiso D q R N f from Nat.and_le_right)
    have hx : X<R^N := Nat.lt_of_le_of_lt le (cap f)
    have loc (i : Nat) (hi : i<N) : ∃ g : Nat → Bool, (∀ j<q,g j=true → f i j=true) ∧
        digito R X i=mascara D q g := by
      apply (subLocal d q _ hd (f i)).1
      rw [←cif f i hi,←cifraAnd,h]
    classical
    let g := fun i => if h : i<N then (loc i h).choose else (fun _ => false)
    refine ⟨g,fun i hi => by simpa [g,hi] using (loc i hi).choose_spec.1,?_⟩
    rw [←reconstruye R N X hR hx]
    apply extPack
    intro i hi
    simpa [g,hi] using (loc i hi).choose_spec.2
  · rintro ⟨g,sub,rfl⟩
    rw [inclusion r N _ _ (cap g)]
    intro i hi
    rw [cif g i hi,cif f i hi]
    exact (subLocal d q _ hd _).2 ⟨g i,sub i hi,rfl⟩

theorem packConcat (R a b : Nat) (f : Nat → Nat) :
    pack R (a+b) f=pack R a f+R^a*pack R b (fun i => f (a+i)) := by
  induction a generalizing f with
  | zero => simp [pack]
  | succ a ih =>
    rw [Nat.succ_add,pack,ih,pack,Nat.pow_succ,Nat.mul_add,Nat.add_assoc]
    congr 1
    simp only [Nat.add_right_comm a _ 1,Nat.succ_add]
    ac_rfl

theorem mascaraInicios (R b h : Nat) (hb : 0<b) :
    pack R (b*h) (fun i => if i%b=0 then 1 else 0)=geometrica (R^b) h := by
  induction h with
  | zero => simp [pack,geometrica]
  | succ h ih =>
    rw [Nat.mul_succ,Nat.add_comm (b*h),packConcat,geometrica]
    have pri : pack R b (fun i => if i%b=0 then 1 else 0)=1 := by
      have eq := extPack R b (fun i => if i%b=0 then 1 else 0)
        (fun i => if i=0 then 1 else 0) (fun i hi => by simp [Nat.mod_eq_of_lt hi])
      rw [eq,monomio _ _ _ _ hb]; simp
    simp [pri,ih]

theorem permisoFisico (R D b h q : Nat) (hb : 0<b) (inicial otro : Nat → Bool) :
    let p := mascara D q otro
    let z := mascara D q inicial
    let G := geometrica R (b*h)
    let B := geometrica (R^b) h
    (permiso D q R (b*h) (fun i => if i%b=0 then inicial else otro) : Int)=
      (p : Int)*G-((p : Int)-z)*B := by
  dsimp only
  let p := mascara D q otro
  let z := mascara D q inicial
  let f := fun i => if i%b=0 then 1 else 0
  let g := fun i => if i%b=0 then 0 else 1
  have bin : H11.Bloques.geometrica R (b*h)=pack R (b*h) g+pack R (b*h) f := by
    rw [←suma,←unidades]
    apply extPack
    intro i _; by_cases hi : i%b=0 <;> simp [g,f,hi]
  have eq : permiso D q R (b*h) (fun i => if i%b=0 then inicial else otro) =
      p*pack R (b*h) g+z*pack R (b*h) f := by
    rw [←packEscalar,←packEscalar,←suma]
    apply extPack
    intro i _; by_cases hi : i%b=0 <;> simp [hi,p,z,g,f]
  change (permiso D q R (b*h) _ : Int)=(p : Int)*_-((p : Int)-z)*_
  rw [eq,bin,←mascaraInicios R b h hb]
  simp only [Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.mul_add,f]
  omega

end H21.Producto
