import Enlace24
namespace E24.Corto
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Forma E24.Filas E24.Control E24.Color
variable {A Q T : Type} {p : Banco A Q} {x y z k : Nat}

noncomputable def mal (p : Banco A Q) (i : Nat) : Nat := by
  classical
  exact if habil p i then 0 else 1

def guardas (p : Banco A Q) (k x : Nat) : Prop :=
  forma (D p) p.n x ∧ marca (D p) k x (mal p)=0 ∧
  marca (D p) k x (unica p.L.length)=0

theorem reales (h : Datos p k) (hx : parte (K (D p) p.n) x) :
    guardas p k x ↔ (codigo p).valida x := by
  classical
  constructor
  · rintro ⟨hf,hm,hu⟩
    rcases (pasa (D:=D p) (a:=p.a) rfl h.hd h.hn hx).mp hf with rfl|⟨b,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨_,.cero⟩
    · exact ⟨_,.sem b⟩
    have hn := h.hk
    by_cases hit : i<k
    · by_cases ha : habil p i
      · obtain ⟨t,he,ht⟩ := ha
        exact ⟨t,.ord hi he ht⟩
      rw [hn,antes (D:=D p) (a:=p.a) rfl h.hd hit] at hm
      simp [mal,ha] at hm
    · have ej : i=k := by omega
      subst i
      rw [hn,seleccion (D:=D p) (a:=p.a) rfl h.hd (Nat.lt_succ_self _),equil,
          ite_eq_left rfl,sumaUnica h.hueco] at hu
      contradiction
  · intro hv
    obtain ⟨hf,ht⟩ := (coincide h hx).mpr hv
    refine ⟨hf,?_,ht _ h.hueco ?_⟩
    · obtain ⟨t,hx⟩ := hv
      cases hx with
      | cero => exact Filas.vacia _ _ _
      | sem b =>
        rw [h.hk]
        exact Filas.origen h.hd _ _ _
      | @ord i t hi he ht =>
        have ha : habil p i := ⟨_,he,ht⟩
        rw [h.hk,antes (D:=D p) (a:=p.a) rfl h.hd (habil_lt h ha)]
        simp [mal,ha]
    · rintro ⟨t,e,_⟩
      simp at e

noncomputable def pos : List T → T → Nat
  | [],_ => 0
  | t::ts,d => by
    classical
    exact if d=t then 0 else 1+pos ts d

theorem tam (l : List T) (d : T) : pos l d≤l.length := by
  classical
  induction l with
  | nil => simp [pos]
  | cons t l ih =>
    rw [pos,List.length_cons]
    split <;> omega

theorem separa {l : List T} {d e : T} (hd : d∈l) :
    pos l d=pos l e ↔ d=e := by
  classical
  induction l with
  | nil => simp at hd
  | cons t l ih =>
    rw [pos,pos]
    by_cases h : d=t
    · subst d
      by_cases he : e=t
      · simp [he]
      simp [he,Ne.symm he];omega
    obtain h' : d∈l := (List.mem_cons.mp hd).resolve_left h
    by_cases he : e=t
    · simp [he,h]
    simp [h,he,ih h']

noncomputable def tag (l : List T) (i : Nat) (d : T) := ((pos l d).testBit i).toNat

theorem paleta {l : List T} {d e : T} (hl : l.length<2^19) (hd : d∈l) :
    (∀ i<19, tag l i d%2=tag l i e%2) ↔ d=e := by
  constructor
  · intro hc
    apply (separa hd).mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<19
    · have hp := hc i hi
      unfold tag at hp
      cases ha : (pos l d).testBit i <;> cases hb : (pos l e).testBit i <;> simp_all
    have lt := Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (n:=2) (by decide) (show 19≤i by omega))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (tam l d) lt),
        Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (tam l e) lt)]
  · intro he i _
    rw [he]

theorem neutro (d : T) (l : List T) (i : Nat) : tag (d::l) i d=0 := by
  classical
  simp [tag,pos]

#print axioms reales
#print axioms tam
#print axioms separa
#print axioms paleta
#print axioms neutro
end E24.Corto
