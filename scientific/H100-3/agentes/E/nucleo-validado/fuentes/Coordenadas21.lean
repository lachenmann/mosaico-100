import C21Bordes

namespace H21.Coordenadas
open H21.Producto H2.FichasE

structure Baldosas (q b h : Nat) (tab : Nat → Ficha) (top : Nat → Nat) (j : Nat → Nat → Nat) : Prop where
  cota : ∀ r<h, ∀ i<b, j r i<q
  marca : ∀ r<h, ∀ i<b, (tab (j r i)).oeste=0 ↔ i=0
  lado : ∀ r<h, ∀ i, i+1<b → (tab (j r (i+1))).oeste=(tab (j r i)).este
  finaliza : ∀ r<h, (tab (j r (b-1))).este=0
  inicial : ∀ i<b, (tab (j 0 i)).norte=top i
  bajo : ∀ r, r+1<h → ∀ i<b, (tab (j (r+1) i)).norte=(tab (j r i)).sur
  final : ∀ i<b, (tab (j (h-1) i)).sur=0

theorem enRango {b h r i : Nat} (hr : r<h) (hi : i<b) : b*r+i<b*h := by
  have m := Nat.mul_le_mul_left b (show r+1≤h by omega)
  rw [Nat.mul_succ] at m; omega

theorem indices {P : Nat → Prop} {b h : Nat} (hb : 0<b)
    (p : ∀ r<h, ∀ i<b, P (b*r+i)) : ∀ k<b*h, P k := by
  intro k hk
  have r : k/b<h := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using hk)
  have e := p (k/b) r (k%b) (Nat.mod_lt _ hb)
  simpa only [Nat.add_comm (b*(k/b)),Nat.mod_add_div] using e

private theorem coordenadas {b h k : Nat} (hb : 0<b) (hk : k<b*h) :
    ∃ r i, r<h ∧ i<b ∧ k=b*r+i := by
  refine ⟨k/b,k%b,(Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using hk),Nat.mod_lt _ hb,?_⟩
  rw [Nat.add_comm,Nat.mod_add_div]

private theorem indiceFin (b r : Nat) (hb : 0<b) : b*r+(b-1)=b*(r+1)-1 := by rw [Nat.mul_succ]; omega

theorem despliega {b h q : Nat} {tab : Nat → Ficha} {top j : Nat → Nat}
    (hb : 0<b) (hh : 0<h) (t : Tablero q b h tab top j) :
    Baldosas q b h tab top (fun r i => j (b*r+i)) := by
  constructor
  · intro r hr i hi; exact t.indice _ (enRango hr hi)
  · intro r hr i hi
    have a := t.comienzo _ (enRango hr hi)
    simpa [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi] using a
  · intro r hr i hi
    have a := t.horizontal _ (enRango hr hi)
    simp only [show b*r+(i+1)≠0 by omega,if_false,show b*r+(i+1)-1=b*r+i by omega] at a
    exact a
  · intro r hr
    by_cases sigue : r+1<h
    · have hlim := enRango (b:=b) sigue hb
      simp only [Nat.add_zero] at hlim
      have next := t.horizontal _ hlim
      have pos : 0<b*(r+1) := Nat.mul_pos hb (by omega)
      have z := (t.comienzo _ hlim).mpr (by simp)
      simpa only [indiceFin _ _ hb,if_neg (Nat.ne_of_gt pos),z] using next.symm
    · simpa only [indiceFin _ _ hb,show r+1=h by omega] using t.extremo
  · intro i hi
    have z := t.vertical _ (enRango (b:=b) hh hi)
    simpa [hi] using z
  · intro r hr i hi
    have l : b≤b*(r+1)+i := by rw [Nat.mul_succ]; omega
    have z := t.vertical _ (enRango (b:=b) hr hi)
    have e : b*(r+1)+i-b=b*r+i := by rw [Nat.mul_succ]; omega
    simpa only [show ¬b*(r+1)+i<b by omega,if_false,e] using z
  · intro i hi
    have r : h-1<h := by omega
    apply t.fondo _ (enRango (b:=b) r hi)
    have z : b*h=b*(h-1)+b := by rw [←Nat.mul_succ,show (h-1).succ=h by omega]
    omega

def lineal (b : Nat) (j : Nat → Nat → Nat) (k : Nat) := j (k/b) (k%b)

theorem acceso {b : Nat} (hb : 0<b) (j : Nat → Nat → Nat) (r i : Nat) (hi : i<b) :
    lineal b j (b*r+i)=j r i := by
  simp only [lineal,Nat.add_comm (b*r),Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hi,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem enrolla {b h q : Nat} {tab : Nat → Ficha} {top : Nat → Nat} {j : Nat → Nat → Nat}
    (hb : 0<b) (hh : 0<h) (t : Baldosas q b h tab top j) : Tablero q b h tab top (lineal b j) := by
  constructor
  · intro k hk; obtain ⟨r,i,hr,hi,rfl⟩ := coordenadas hb hk
    rw [acceso hb j r i hi]; exact t.cota _ hr _ hi
  · intro k hk; obtain ⟨r,i,hr,hi,rfl⟩ := coordenadas hb hk
    rw [acceso hb j r i hi,Nat.add_comm (b*r),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
    exact t.marca _ hr _ hi
  · intro k hk; obtain ⟨r,i,hr,hi,rfl⟩ := coordenadas hb hk
    rw [acceso hb j r i hi]
    cases i with
    | zero =>
      rw [(t.marca _ hr 0 hb).mpr rfl,Nat.add_zero]
      cases r with
      | zero => simp
      | succ r =>
        have ne : 0<b*(r+1) := Nat.mul_pos hb (by omega)
        rw [if_neg (Nat.ne_of_gt ne),←indiceFin b r hb,acceso hb j r (b-1) (by omega),t.finaliza r (by omega)]
    | succ i =>
      rw [if_neg (by omega),show b*r+i.succ-1=b*r+i by omega,acceso hb j r i (by omega)]
      exact t.lado r hr i hi
  · intro k hk; obtain ⟨r,i,hr,hi,rfl⟩ := coordenadas hb hk
    rw [acceso hb j r i hi]
    cases r with
    | zero => simpa [hi] using t.inicial i hi
    | succ r =>
      have g : b≤b*(r+1)+i := by rw [Nat.mul_succ]; omega
      have dec : b*(r+1)+i-b=b*r+i := by rw [Nat.mul_succ]; omega
      rw [if_neg (by omega),dec,acceso hb j r i hi]
      exact t.bajo r hr i hi
  · have k : h-1+1=h := by omega
    rw [show b*h-1=b*(h-1)+(b-1) by rw [indiceFin _ _ hb,k],acceso hb j _ _ (by omega)]
    exact t.finaliza _ (by omega)
  · intro k hk; obtain ⟨r,i,hr,hi,rfl⟩ := coordenadas hb hk; intro ult
    rw [acceso hb j r i hi]
    have last : r=h-1 := by
      by_cases hr2 : r+1<h
      · have bound := enRango (b:=b) hr2 hi
        rw [Nat.mul_succ] at bound; omega
      · omega
    rw [last]; exact t.final _ hi

#print axioms despliega
#print axioms enrolla
end H21.Coordenadas
