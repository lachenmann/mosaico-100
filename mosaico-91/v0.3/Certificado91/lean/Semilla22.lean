import Selector22
namespace E22.Semilla
open E22.Cifras E22.Selector E17.Fichas Mosaico96.Enlace E18.Puente
variable {A Q : Type} {T : Tabla A Q} {c : Codigo A Q}
  {us : List Nat} {R w : Nat} {bs : List Bool} {zs xs : List (V A)}

theorem resto (gt : 16<R) (bs : List Bool) : semillas R (bs.map entero) < R^bs.length := by
  induction bs with
  | nil => simp [semillas]
  | cons b bs ih =>
    have h := Nat.mul_le_mul_left R ih
    rw [Nat.mul_succ] at h
    rw [List.map_cons,semillas,List.length_cons,Nat.pow_succ']
    have e : (4-2*entero b).toNat ≤ 4 := by cases b <;> decide
    omega

theorem valor (f : Fiel c T) (R : Nat)
    (p : Curso c .cero (List.replicate bs.length .cero ++ xs) us)
    (e : us.map c.s = bs.map V.semilla ++ zs) :
    comp c.K R us=semillas R (bs.map entero)+R^bs.length*comp c.K R (us.drop bs.length) := by
  induction bs generalizing us with
  | nil => simp [semillas]
  | cons b bs ih =>
    cases us with
    | nil => simp at e
    | cons u us =>
      rw [List.map_cons,List.map_cons,List.cons_append,List.cons.injEq] at e
      rw [List.length_cons,List.replicate_succ,List.cons_append,masIff] at p
      obtain ⟨⟨a,_,n⟩,h⟩ := p
      have he : c.e u=.cero := by
        have g := f.regla a
        rw [n] at g
        generalize c.o u=o, c.e u=v, c.s u=z at *
        cases g <;> first | rfl | contradiction
      rw [he] at h
      have b0 := f.semilla a e.1
      have eq : c.K-u=(4-2*entero b).toNat := by rw [b0];cases b <;> decide
      rw [List.length_cons,List.drop_succ_cons,List.map_cons,semillas,Nat.pow_succ']
      change c.K-u+R*comp c.K R us=_
      rw [eq,ih h e.2,Nat.mul_add,Nat.mul_assoc R (R^_),Nat.add_assoc]

theorem origen (f : Fiel c T) (pr : R%2=0)
    (hw : 0<w) (le : w≤us.length) (pa : comp c.K R us%2=0)
    (h : Curso c .cero (List.replicate w .cero ++ us.map c.s) us) :
    ∃ bs zs, bs≠[] ∧ bs.length=w ∧ Plano T (bs.map V.semilla) ∧
      us.map c.s = bs.map V.semilla ++ zs := by
  have h1 := (desarma f h).2
  let as := (us.map c.s).take w
  have leng : as.length=w := by simp [as,Nat.min_eq_left le]
  have plano : Plano T as := by
    refine ⟨us.length-w,(us.map c.s).drop w,?_⟩
    rw [leng,Nat.add_sub_of_le le,show as ++ (us.map c.s).drop w=us.map c.s from List.take_append_drop ..]
    exact h1
  have hd : ∃ a ds, as=a::ds ∧ a≠.cero := by
    cases us with
    | nil => simp at le;omega
    | cons u us =>
      cases w with
      | zero => contradiction
      | succ w =>
        refine ⟨c.s u,_,rfl,?_⟩
        rw [List.replicate_succ,List.cons_append,masIff] at h
        intro z
        have hu := f.nula h.1.1 h.1.2.2 z
        change (c.K-u+R*comp c.K R us)%2=0 at pa
        rw [hu,Nat.sub_zero,Nat.add_mod,Nat.mul_mod R,pr,Nat.zero_mul,Nat.add_zero,
          Nat.mod_mod,f.impar] at pa
        contradiction
  obtain ⟨a,ds,eq,hne⟩ := hd
  rw [eq] at plano
  obtain ⟨b,bs,hb,hs,_⟩ := origen_iff.mp ⟨hne,plano⟩
  have hc : as=(b::bs).map V.semilla := by rw [eq,hb,hs,List.map_cons]
  refine ⟨b::bs,(us.map c.s).drop w,by simp,?_,?_,?_⟩
  · rw [hc,List.length_map] at leng;exact leng
  · rw [←hc,eq];exact plano
  · rw [←hc];exact (List.take_append_drop ..).symm

theorem positivo (f : Fiel c T) (R : Nat) (ne : bs≠[])
    (p : Curso c .cero (List.replicate bs.length .cero ++ us.map c.s) us)
    (e : us.map c.s = bs.map V.semilla ++ zs) :
    bs.length<us.length ∧ 0<comp c.K R (us.drop bs.length) := by
  have q := (desarma f p).2
  rw [e] at q
  have l := longitud q
  rw [List.length_append,List.length_map] at l
  have lt : bs.length<us.length := by
    by_cases a : zs=[]
    · subst zs
      rw [List.length_nil,Nat.add_zero] at l
      rw [←l,List.append_nil] at q
      have g := (techo (n:=0) (xs:=bs.map V.semilla) (ys:=bs.map V.semilla)
        (zs:=[]) (by simpa using q)).2
      cases bs with
      | nil => contradiction
      | cons b bs => rw [List.map_cons] at g;cases g
    · have : zs.length≠0 := by simpa using a
      omega
  refine ⟨lt,?_⟩
  have hv : ∀ a∈us, c.valida a := by
    clear q
    generalize e1 : H.cero = v, e2 : (List.replicate bs.length V.cero ++ us.map c.s) = xs at p
    clear e1 e2 e l lt
    induction p with
    | fin => simp
    | mas h _ ih => exact List.forall_mem_cons.mpr ⟨h,ih⟩
  have de : (us.drop bs.length).length>0 := by rw [List.length_drop];omega
  have hv' : ∀ a∈us.drop bs.length, c.valida a :=
    fun a h => hv a (List.mem_of_mem_drop h)
  cases he : us.drop bs.length with
  | nil => rw [he] at de;contradiction
  | cons u vs =>
    rw [he] at hv'
    have b := f.propia (hv' u (by simp))
    change 0 < c.K-u + R*comp c.K R vs
    omega

theorem paridad (f : Fiel c T) (pr : R%2=0) (ne : bs≠[])
    {xs : List (V A)} (h : Curso c .cero (List.replicate bs.length .cero ++ xs) us)
    (e : us.map c.s=bs.map V.semilla ++ zs) :
    0<suma R us ∧ (comp c.K R us)%2=0 := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    cases us with
    | nil => simp at e
    | cons u us =>
      rw [List.map_cons,List.map_cons,List.cons_append,List.cons.injEq] at e
      rw [List.length_cons,List.replicate_succ,List.cons_append,masIff] at h
      have hv := f.semilla h.1.1 e.1
      have h0 := f.impar
      change 0 < u+R*suma R us ∧ (c.K-u+R*comp c.K R us)%2=0
      rw [Nat.add_mod,Nat.mul_mod R,pr,Nat.zero_mul,Nat.add_zero,Nat.mod_mod]
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;> omega

#print axioms resto
#print axioms valor
#print axioms origen
#print axioms positivo
#print axioms paridad
end E22.Semilla
