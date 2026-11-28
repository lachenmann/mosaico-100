import MaquinaTransporte

namespace H22.Paridad
open H11.Fuente

def prolonga {α : Type} (t : α × List Bool) := (t.1,t.2++[true])

theorem campoFinal (xs : List Bool) :
    campo (xs++[true])=(campo xs).map prolonga := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [List.cons_append,campo,ih]
      cases e : campo xs with
      | none => rfl
      | some t => cases t; rfl

theorem instrFinal (xs : List Bool) (n : Nat) :
    instruccion n (xs++[true])=(instruccion n xs).map prolonga := by
  unfold instruccion
  rw [campoFinal]
  cases a : campo xs with
  | none => rfl
  | some t =>
    obtain ⟨op,ys⟩ := t
    simp only [Option.map_some,prolonga,Option.bind_some,bind,pure]
    split <;> try rfl
    all_goals
      rw [campoFinal]
      cases b : campo ys with
      | none => rfl
      | some t =>
        obtain ⟨r,zs⟩ := t
        simp only [Option.map_some,prolonga,Option.bind_some]
        rw [campoFinal]
        cases c : campo zs with
        | none => rfl
        | some t =>
          obtain ⟨j,fin⟩ := t
          by_cases hj : j<n <;> simp [hj,prolonga,guard]
          all_goals try rfl
          all_goals try simp only [campoFinal]
          all_goals cases h : campo fin with
            | none => rfl
            | some u => obtain ⟨v,rs⟩ := u; by_cases hv : v<n <;> simp [hv,prolonga,Function.comp_def] <;> rfl

theorem listaFinal (n k : Nat) (xs : List Bool) : lista n k (xs++[true])=none := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    simp only [lista,instrFinal]
    cases e : instruccion n xs with
    | none => rfl
    | some t => obtain ⟨i,ys⟩ := t; simp [prolonga,ih]

theorem emisor (e p : Nat) (em : Emite e p) : e.testBit 0=false := by
  obtain ⟨pr,s,t,h,_,_⟩ := em
  have grande : 2≤e := by
    by_cases a : e=0
    · subst e; change none=some pr at h; contradiction
    by_cases b : e=1
    · subst e; change none=some pr at h; contradiction
    omega
  by_cases par : e.testBit 0=false
  · exact par
  · have imp : e.testBit 0=true := by cases b : e.testBit 0 <;> simp_all
    unfold decodifica at h
    simp only [guard,show 0<e by omega,ite_true,pure,bind,Option.bind_some] at h
    change (campo (H12.Maquina.carga e) >>= _) = some pr at h
    rw [H12.Maquina.cargaPaso e grande,imp,campoFinal] at h
    cases a : campo (H12.Maquina.carga (e/2)) with
    | none => simp [a] at h
    | some u =>
      obtain ⟨n,ys⟩ := u
      by_cases hp : 0<n <;> simp [a,prolonga,hp,listaFinal] at h

#print axioms emisor
end H22.Paridad
