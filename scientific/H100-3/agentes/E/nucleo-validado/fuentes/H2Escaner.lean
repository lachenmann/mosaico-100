import H2FilaBits

namespace H2.Escaner
open H2.FilaE H2.FichasE H2.BitsE

def finaliza (q : Nat) : Bool := decide (q=1 ∨ q=4 ∨ q=5)
def sigue (w n : Nat) := (interior w n).head?

def celdaOK (w n : Nat) := match sigue w n with
  | none => decide (interior w n=[])
  | some (e,s) => decide (0<e ∧ e≤122 ∧ interior w n=frontera e s)

theorem catalogo (w : Fin 122) (n : Fin 4) : celdaOK (w.val+1) (n.val+1)=true := by decide +revert

theorem catalogoNat (w n : Nat) (hw : 0<w ∧ w≤122) (hn : 0<n ∧ n≤4) :
    match sigue w n with
    | none => interior w n=[]
    | some (e,s) => 0<e ∧ e≤122 ∧ interior w n=frontera e s := by
  have h := catalogo ⟨w-1,by omega⟩ ⟨n-1,by omega⟩
  change celdaOK (w-1+1) (n-1+1)=true at h
  rw [show w-1+1=w by omega,show n-1+1=n by omega] at h
  cases eq : sigue w n with
  | none => simpa [celdaOK,eq] using h
  | some z => obtain ⟨a,b⟩ := z; simpa [celdaOK,eq] using h

theorem positiva {w e n s : Nat} (hw : 0<w) (he : 0<e)
    (hf : (⟨w,e,n,s⟩ : Ficha) ∈ literal) : sigue w n = some (e,s) := by
  rcases (fichaGlobal _).mp hf with ⟨_,_,h,_,_⟩|⟨hw1,hw2,hn1,hn2,t⟩
  · exact False.elim ((Nat.ne_of_gt hw) h)
  · change (e,s)∈interior w n at t
    have h := catalogoNat w n ⟨hw1,hw2⟩ ⟨hn1,hn2⟩
    cases g : sigue w n with
    | none => simp [g] at h; simp [h] at t
    | some z =>
      obtain ⟨j,a⟩ := z
      simp only [g] at h
      rw [h.2.2] at t
      unfold frontera at t; split at t <;> simp at t <;> grind

def consO (s : Nat) : Option (List Nat) → Option (List Nat)
  | none => none
  | some ss => some (s::ss)

def escanea (w : Nat) : List Nat → Option (List Nat)
  | [] => if finaliza w then some [] else none
  | n::ns => match sigue w n with
    | none => none
    | some (e,s) => consO s (escanea e ns)

theorem atraviesa {w e ns ss} (h : Cadena w ns ss e) (hw : 0<w) (cola : List Nat) :
    escanea w (ns++cola) = (escanea e cola).map (ss++·) := by
  induction h with
  | vacia q => simp
  | cons he ht hc ih =>
    simp only [List.cons_append,escanea,positiva hw he ht,ih he]
    cases escanea _ cola <;> rfl

theorem escaneaCopia (ns : List Nat) (h : ∀ n∈ns, 0<n ∧ n≤4) : escanea 1 ns=some ns := by
  have hh := atraviesa (copiaColores ns h) (by decide) []
  simpa [escanea,finaliza] using hh

theorem norteNormal (xs : List Bool) : ∀ n∈normales xs, 0<n ∧ n≤4 := by
  intro n hn
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hn
  cases b <;> decide

theorem norteBanda (xs : List Bloque) : ∀ n∈bandas xs, 0<n ∧ n≤4 := by
  intro n hn
  obtain ⟨⟨b,bs⟩,_,h⟩ := List.mem_flatMap.mp hn
  rcases List.mem_cons.mp h with h|h
  · subst n; cases b <;> change 0 < 3 + _ ∧ 3 + _ ≤ 4 <;> simp [Bool.toNat]
  · exact norteNormal bs n h

theorem sigueOperacion (q : Estado) (b : Bool) :
    sigue (estado q) (1+b.toNat)=
      (paso q b).map (fun (r,c) => (estado r,1+c.toNat)) := by
  cases q <;> cases b <;> rfl

theorem baseActiva (q : Estado) (xs : List Bloque) :
    escanea (estado q) (bandas xs) = if q=.copia ∨ q=.cero then some (bandas xs) else none := by
  cases xs with
  | nil => cases q <;> rfl
  | cons x xs =>
    have hu : ∀ n∈normales x.2 ++ bandas xs, 0<n ∧ n≤4 := by
      intro n hn
      rcases List.mem_append.mp hn with h|h
      · exact norteNormal _ _ h
      · exact norteBanda _ _ h
    change escanea (estado q) ((3+x.1.toNat)::(normales x.2++bandas xs))=_
    have marca : sigue 4 (3+x.1.toNat)=some (1,3+x.1.toNat) := by cases x.1 <;> rfl
    have inc : sigue 2 (3+x.1.toNat)=none := by cases x.1 <;> rfl
    have dec : sigue 3 (3+x.1.toNat)=none := by cases x.1 <;> rfl
    cases q with
    | copia =>
      change escanea 1 (bandas (x::xs))=some (bandas (x::xs))
      exact escaneaCopia _ (norteBanda _)
    | acarreo => simp [estado,escanea,inc]
    | prestamo => simp [estado,escanea,dec]
    | cero =>
      change escanea 4 ((3+x.1.toNat)::(normales x.2++bandas xs))=some ((3+x.1.toNat)::(normales x.2++bandas xs))
      rw [escanea,marca]
      change consO _ (escanea 1 _)=_
      rw [escaneaCopia _ hu]; rfl

theorem activo (q : Estado) (xs : List Bool) (despues : List Bloque) :
    escanea (estado q) (normales xs ++ bandas despues) =
    (cruza q xs).map (fun ys => normales ys ++ bandas despues) := by
  induction xs generalizing q with
  | nil => cases q <;> simp [normales,baseActiva,cruza]
  | cons b xs ih =>
    change escanea (estado q) ((1+b.toNat)::(normales xs++bandas despues))=_
    rw [escanea,sigueOperacion]
    cases hh : paso q b with
    | none => simp [cruza,hh]
    | some z =>
      obtain ⟨r,c⟩ := z
      simp only [Option.map_some,ih,cruza,hh]
      cases cruza r xs <;> rfl

theorem datosPaso (w n e s : Nat) (hw : 0<w ∧ w≤122) (hn : 0<n ∧ n≤4)
    (hp : sigue w n=some (e,s)) :
    0<e ∧ e≤122 ∧ interior w n=frontera e s := by
  have h := catalogoNat w n hw hn
  simpa only [hp] using h

theorem miembroPos {w n e s : Nat} (hw : 0<w ∧ w≤122) (hn : 0<n ∧ n≤4)
    (hp : sigue w n=some (e,s)) : (⟨w,e,n,s⟩ : Ficha) ∈ literal := by
  apply (interiorFisico _ _ _ _ hw hn).mpr
  rw [(datosPaso _ _ _ _ hw hn hp).2.2]
  unfold frontera; split <;> simp

theorem miembroFin {w n s : Nat} (hw : 0<w ∧ w≤122) (hn : 0<n ∧ n≤4) :
    (⟨w,0,n,s⟩ : Ficha) ∈ literal ↔ ∃ e, sigue w n = some (e,s) ∧ finaliza e=true := by
  rw [interiorFisico _ _ _ _ hw hn]
  have hh := catalogoNat w n hw hn
  cases h : sigue w n with
  | none => simp [h] at hh; simp [hh]
  | some st =>
    obtain ⟨r,z⟩ := st
    simp only [h] at hh
    rw [hh.2.2]
    unfold frontera finaliza
    split <;> simp_all <;> grind

theorem noInteriorCero {n ns ss} (hn : n≤4) : ¬ Lee (fun f => f∈literal) 0 (n::ns) ss := by
  intro h
  cases h with
  | paso ht _ =>
    rcases (fichaGlobal _).mp ht with ⟨k,_,_,eq,_⟩|⟨hp,_⟩
    · change n=5+k at eq; omega
    · exact (Nat.lt_irrefl 0) hp

private theorem fin_iff (w : Nat) (ss : List Nat) :
    Lee (fun f => f∈literal) w [] ss ↔ w=0 ∧ ss=[] := by
  constructor
  · intro h; cases h; simp
  · rintro ⟨rfl,rfl⟩; exact .borde

private theorem cons_iff (w n s : Nat) (ns ss : List Nat) :
    Lee (fun f => f∈literal) w (n::ns) (s::ss) ↔
    ∃ e, (⟨w,e,n,s⟩ : Ficha) ∈ literal ∧ Lee (fun f => f∈literal) e ns ss := by
  constructor
  · intro h; cases h with | paso ht h => exact ⟨_,ht,h⟩
  · rintro ⟨_,ht,h⟩; exact .paso ht h

theorem fisicoEscaner (ns ss : List Nat) (w : Nat) (hw : 0<w ∧ w≤122)
    (hne : ns≠[]) (hn : ∀ n∈ns, 0<n ∧ n≤4) :
    Lee (fun f => f∈literal) w ns ss ↔ escanea w ns=some ss := by
  induction ns generalizing w ss with
  | nil => contradiction
  | cons n ns ih =>
    have hn1 := hn n (by simp)
    have ht : ∀ k∈ns, 0<k ∧ k≤4 := fun k hk => hn k (by simp [hk])
    cases ss with
    | nil =>
      constructor
      · intro h; cases h
      · simp only [escanea]
        cases sigue w n with
        | none => simp
        | some z => obtain ⟨e,s⟩ := z; cases eq : escanea e ns <;> simp [consO,eq]
    | cons s ss =>
      rw [cons_iff]
      cases ns with
      | nil =>
        simp only [fin_iff]
        constructor
        · rintro ⟨e,h,rfl,rfl⟩
          obtain ⟨e,hp,hf⟩ := (miembroFin hw hn1).mp h
          simp [escanea,hp,hf,consO]
        · intro h
          cases g : sigue w n with
          | none => simp [escanea,g] at h
          | some r =>
            obtain ⟨e,t⟩ := r
            cases hf : finaliza e <;> simp [escanea,g,hf,consO] at h
            obtain ⟨rfl,rfl⟩ := h
            exact ⟨0,(miembroFin hw hn1).mpr ⟨e,g,hf⟩,rfl,rfl⟩
      | cons n' ns' =>
        constructor
        · rintro ⟨e,he,hrest⟩
          have pos : 0<e := by
            by_cases ne : e=0
            · subst e
              exact False.elim (noInteriorCero (ht n' (by simp)).2 hrest)
            · omega
          have hp := positiva hw.1 pos he
          have lim := datosPaso _ _ _ _ hw hn1 hp
          have r := (ih ss e ⟨pos,lim.2.1⟩ (by simp) ht).mp hrest
          rw [escanea,hp]
          change consO s (escanea e (n'::ns'))=some (s::ss)
          rw [r]; rfl
        · intro h
          cases hp : sigue w n with
          | none => simp [escanea,hp] at h
          | some z =>
            obtain ⟨e,t⟩ := z
            rw [escanea,hp] at h
            change consO t (escanea e (n'::ns'))=some (s::ss) at h
            cases hs : escanea e (n'::ns') with
            | none => simp [hs,consO] at h
            | some ys =>
              simp [hs,consO] at h
              obtain ⟨rfl,rfl⟩ := h
              have lim := datosPaso _ _ _ _ hw hn1 hp
              exact ⟨e,miembroPos hw hn1 hp,(ih ys e ⟨lim.1,lim.2.1⟩ (by simp) ht).mpr hs⟩

#print axioms positiva
#print axioms atraviesa
#print axioms activo
#print axioms fisicoEscaner
end H2.Escaner
