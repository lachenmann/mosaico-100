import H2Banco40

namespace H22.Banco
open H2.FilaE H2.FichasE H2.Banco40 H2.BitsE H2.Escaner H2.Operacion
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Basta que el registro seleccionado tenga índice inferior a 40. La lista
de registros posteriores es arbitraria. -/
theorem accionEnBanco (m : Fin 3) (dst : Nat) (a : Banco) (h : reg a<40) :
    accion m (reg a) dst (cabeza a).1 (norte a)=actualiza m dst a := by
  cases a with
  | inicial x post => simpa only [efecto,cabeza,cola,norte,reg,actualiza] using primero m dst x post
  | posterior x pre t post =>
    simp only [reg] at h
    simpa only [efecto,cabeza,cola,norte,reg,actualiza] using H2.Operacion.posterior m dst x t pre post (by omega)

theorem filaVariable (pc : Fin 213) (a : Banco) (hr : reg a=objetivo pc) (hn : norte a≠[])
    (ys : List Nat) :
    Lee (fun f => f∈literal) 0 ((5+2*pc.val+(cabeza a).1.toNat)::norte a) ys ↔ siguiente pc a ys := by
  have hc (n : Nat) (h : n∈norte a) : 0<n ∧ n≤4 := by
    rcases List.mem_append.mp h with h|h
    · exact norteNormal _ _ h
    · exact norteBanda _ _ h
  rw [pasoInterprete _ _ _ _ hn hc]
  unfold siguiente instruccion
  have lim : reg a<40 := hr ▸ acotado pc
  cases hp : H100.Interprete.programa pc with
  | none => rfl
  | some ins =>
    cases ins with
    | inc r j =>
      have eq : reg a=r := by simpa [objetivo,hp] using hr
      simp only [←eq,accionEnBanco _ _ a lim]
    | dec r z j =>
      have eq : reg a=r := by simpa [objetivo,hp] using hr
      simp only [←eq,accionEnBanco _ _ a lim]
    | _ => rfl

theorem ubicaVariable (pc : Fin 213) (rs : List Bloque) (h : objetivo pc<rs.length) :
    ∃ a, banco a=rs ∧ reg a=objetivo pc := by
  cases rs with
  | nil => simp at h
  | cons x rs =>
    cases hr : objetivo pc with
    | zero => exact ⟨.inicial x rs,rfl,rfl⟩
    | succ j =>
      have lim : j<rs.length := by simp [hr] at h; omega
      obtain ⟨pre,t,post,hp,hl⟩ := separa rs j lim
      exact ⟨.posterior x pre t post,congrArg (x::·) hp.symm,congrArg (·+1) hl⟩

abbrev LeeF := Lee (fun f => f∈literal)

private theorem sale (o n s : Nat) (hf : (⟨o,0,n,s⟩:Ficha)∈literal)
    (hn : n≤4) (hs : 0<s) :
    (⟨o,1,n,s⟩:Ficha)∈literal ∨ (⟨o,4,n,s⟩:Ficha)∈literal := by
  have cmp : literal.all (fun f => decide (f.este=0 → f.norte≤4 → 0<f.sur →
      (1,f.sur)∈interior f.oeste f.norte ∨ (4,f.sur)∈interior f.oeste f.norte))=true := by decide
  have aux := of_decide_eq_true ((List.all_eq_true.mp cmp) _ hf)
  rcases (fichaGlobal _).mp hf with h|⟨o1,o2,n1,n2,_⟩
  · obtain ⟨k,_,_,h,_⟩ := h
    change n=5+k at h
    omega
  · rcases aux rfl hn hs with h|h
    · exact Or.inl ((interiorFisico _ _ _ _ ⟨o1,o2⟩ ⟨n1,n2⟩).mpr h)
    · exact Or.inr ((interiorFisico _ _ _ _ ⟨o1,o2⟩ ⟨n1,n2⟩).mpr h)

private theorem copiaUno (n : Nat) (hn : n=1 ∨ n=3) (e : Nat) (he : e=0 ∨ e=1) :
    (⟨1,e,n,n⟩ : Ficha)∈literal := by
  rcases hn with rfl|rfl <;> rcases he with rfl|rfl <;>
    apply (interiorFisico _ _ _ _ (by decide) (by decide)).mpr <;> decide

private theorem copiaCuatro (e : Nat) (he : e=0 ∨ e=1) : (⟨4,e,3,3⟩:Ficha)∈literal := by
  rcases he with rfl|rfl <;> apply (interiorFisico _ _ _ _ (by decide) (by decide)).mpr <;> decide

private theorem colaNula (ns : List Nat) (hc : ∀ n∈ns, n=1 ∨ n=3) (nz : ns≠[]) : LeeF 1 ns ns := by
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    have hn := hc n (by simp)
    by_cases v : ns=[]
    · subst ns; exact .paso (copiaUno n hn 0 (.inl rfl)) .borde
    · exact .paso (copiaUno n hn 1 (.inr rfl)) (ih (fun k hk => hc k (by simp [hk])) v)

private theorem colaConMarca (o : Nat) (ho : o=1 ∨ o=4) (ns : List Nat) (hc : ∀ n∈ns, n=1 ∨ n=3) :
    LeeF o (3::ns) (3::ns) := by
  rcases ho with rfl|rfl
  · exact colaNula _ (by intro n h; rcases List.mem_cons.mp h with rfl|h; exact .inr rfl; exact hc n h) (by simp)
  · by_cases v : ns=[]
    · subst ns; exact .paso (copiaCuatro 0 (.inl rfl)) .borde
    · exact .paso (copiaCuatro 1 (.inr rfl)) (colaNula ns hc v)

/-- Si las filas terminan con norte interior y sur positivo, pueden recibir
al final cualquier sucesión de registros de bits cero que empieza en marca. -/
theorem extiende {o : Nat} {ns ss : List Nat} (h : LeeF o ns ss) (pre post : List Nat)
    (n s : Nat) (en_ : ns=pre++[n]) (es : ss=post++[s]) (hn : n≤4) (hs : 0<s)
    (z : List Nat) (hz : ∀ t∈z, t=1 ∨ t=3) :
    LeeF o (ns++3::z) (ss++3::z) := by
  induction h generalizing pre post with
  | borde => simp at en_
  | @paso w e x y xs ys tile tail ih =>
    cases pre with
    | nil =>
      simp at en_
      obtain ⟨rfl,rfl⟩ := en_
      cases tail with
      | borde =>
        have len := congrArg List.length es
        simp at len
        subst post
        simp at es
        subst y
        rcases sale _ _ _ tile hn hs with f|f
        · exact .paso f (colaConMarca 1 (.inl rfl) z hz)
        · exact .paso f (colaConMarca 4 (.inr rfl) z hz)
    | cons a as_ =>
      simp at en_
      rcases en_ with ⟨_,xn⟩
      cases post with
      | nil =>
        simp at es
        rcases es with ⟨_,rfl⟩
        cases tail with
        | borde => simp at xn
      | cons b bs =>
        simp at es
        exact .paso tile (ih as_ bs xn es.2)

#print axioms filaVariable
#print axioms ubicaVariable
#print axioms extiende
end H22.Banco
