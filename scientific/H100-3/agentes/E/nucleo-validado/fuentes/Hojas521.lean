import Std

namespace H12.Hojas521

abbrev Pos := {x : Int // 0 < x}
def desplaza (n : Nat) : Pos := ⟨(n:Int)+1,by omega⟩
def desfasa (x : Pos) : Nat := x.val.toNat-1
theorem recupera (x : Pos) : desplaza (desfasa x) = x := by
  apply Subtype.ext
  have := x.property
  simp only [desplaza,desfasa]; omega
theorem deshace (n : Nat) : desfasa (desplaza n) = n := by
  simp only [desfasa,desplaza]; omega

@[ext] structure Registro where
  X : Nat
  V : Nat
  ultimo : Nat
  margenV : Pos
  margenX : Pos

@[ext] structure Datos where
  H : Pos
  N : Pos
  T : Pos
  R : Pos
  ancho : Pos
  M : Fin 315 → Nat
  reg : Fin 40 → Registro
  banda : Pos

def Registro.lee (r : Registro) (k : Nat) : Pos :=
  match k with
  | 0 => desplaza r.X
  | 1 => desplaza r.V
  | 2 => desplaza r.ultimo
  | 3 => r.margenV
  | _ => r.margenX

def codifica (d : Datos) (j : Fin 521) : Pos :=
  let i := j.val
  if i=0 then d.H else if i=1 then d.N else if i=2 then d.T else if i=3 then d.R
  else if i=4 then d.ancho else if h : i<320 then desplaza (d.M ⟨i-5,by omega⟩)
  else if r : i<520 then (d.reg ⟨(i-320)/5,by omega⟩).lee ((i-320)%5)
  else d.banda

def im (j : Fin 315) : Fin 521 := ⟨5+j.val,by omega⟩
def ir (r : Fin 40) (k : Fin 5) : Fin 521 := ⟨320+5*r.val+k.val,by omega⟩

def descodifica (u : Fin 521 → Pos) : Datos :=
  ⟨u 0,u 1,u 2,u 3,u 4,fun j => desfasa (u (im j)),fun r =>
    ⟨desfasa (u (ir r 0)),desfasa (u (ir r 1)),desfasa (u (ir r 2)),u (ir r 3),u (ir r 4)⟩,u 520⟩

theorem posicionMascara (d : Datos) (j : Fin 315) :
    codifica d (im j) = desplaza (d.M j) := by
  have h := j.isLt
  have hsub : 5+j.val-5=j.val := by omega
  simp (disch := omega) only [codifica,im,ite_eq_right,dite_eq_left,hsub]

theorem posicionRegistro (d : Datos) (r : Fin 40) (k : Fin 5) :
    codifica d (ir r k) = (d.reg r).lee k.val := by
  have hr := r.isLt
  have hk := k.isLt
  have hdiv : (320+5*r.val+k.val-320)/5=r.val := by omega
  have hmod : (320+5*r.val+k.val-320)%5=k.val := by omega
  simp (disch := omega) only [codifica,ir,ite_eq_right,dite_eq_right,dite_eq_left,hdiv,hmod]

theorem izquierda (d : Datos) : descodifica (codifica d) = d := by
  apply Datos.ext
  all_goals first | rfl | skip
  · funext i
    exact (congrArg desfasa (posicionMascara d i)).trans (deshace _)
  · funext r
    apply Registro.ext
    · exact (congrArg desfasa (posicionRegistro d r 0)).trans (deshace _)
    · exact (congrArg desfasa (posicionRegistro d r 1)).trans (deshace _)
    · exact (congrArg desfasa (posicionRegistro d r 2)).trans (deshace _)
    · exact posicionRegistro d r 3
    · exact posicionRegistro d r 4

theorem derecha (u : Fin 521 → Pos) : codifica (descodifica u) = u := by
  funext j
  by_cases a : j.val<5
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by
      have o : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
      rcases o with h|h|h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  by_cases m : j.val<320
  · let k : Fin 315 := ⟨j.val-5,by omega⟩
    have eq : im k=j := Fin.ext (by change 5+(j.val-5)=j.val; omega)
    rw [←eq,posicionMascara]; exact recupera _
  by_cases r : j.val<520
  · let x : Fin 40 := ⟨(j.val-320)/5,by omega⟩
    let k : Fin 5 := ⟨(j.val-320)%5,by omega⟩
    have eq : ir x k=j := Fin.ext (by change 320+5*((j.val-320)/5)+(j.val-320)%5=j.val; omega)
    rw [←eq,posicionRegistro]
    have index (k : Fin 5) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by decide +revert
    rcases index k with h|h|h|h|h <;> rw [h]
    · exact recupera _
    · exact recupera _
    · exact recupera _
    · rfl
    · rfl
  · have eq : j=520 := Fin.ext (by change j.val=520; omega)
    subst j; rfl

#print axioms derecha
#print axioms izquierda
end H12.Hojas521
