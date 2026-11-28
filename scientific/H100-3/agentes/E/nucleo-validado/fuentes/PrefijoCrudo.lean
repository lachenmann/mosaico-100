import PrefijoLectura

namespace H12.Prefijo
open H100.Circuito

noncomputable def cotejoCrudo : Termino → Nat → Bool
  | .hilo i,j => decide (destino j=i)
  | .op op a b,j =>
    match op,crudo j with
    | .add,.suma u v | .sub,.resta u v | .mul,.prod u v => cotejoCrudo a u && cotejoCrudo b v
    | _,_ => false

theorem valorCrudo (σ : String → Int) (t : Termino) (j : Nat) (hj : j<4220)
    (h : cotejoCrudo t j=true) : t.eval σ = valor crudo σ j := by
  induction t generalizing j with
  | hilo i =>
    have e : destino j=i := of_decide_eq_true h
    exact (e ▸ eval_crudo_eq_json σ j hj).symm
  | op o a b ha hb =>
    have vt := todos_correcto 13 0 j tabla_local (by omega) (by omega)
    simp only [cotejaNodo,hj,ite_true,localOK,Bool.and_eq_true] at vt
    have orden := vt.1.1
    rw [valor_ec _ _ _ orden]
    cases o <;> cases hn : crudo j <;> simp [cotejoCrudo,hn] at h
    all_goals
      simp only [hn,Nodo.orden,decide_eq_true_eq] at orden
      simp only [Termino.eval,Oper.int,Nodo.eval]
      rw [ha _ (by omega) h.1,hb _ (by omega) h.2]

noncomputable def extremosOK (i : Nat) :=
  let (a,b) := extremosPrefijo i
  let (u,v) := obligaciones.leer i
  cotejoCrudo a u && cotejoCrudo b v

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem tablaCruda : todos (fun i => if i<378 then extremosOK i else true) 9 0=true := by rfl

def puertoPCrudo := horner (add (mul cero potencia315) (mul prohibido (Termino.hilo 522))) mascarasRegistro

theorem puertosCrudos : cotejoCrudo puertoL 3797 = true ∧ cotejoCrudo puertoPCrudo 3977 = true ∧
    destino 3797=3098 ∧ destino 3977=3274 := by exact ⟨rfl,rfl,rfl,rfl⟩

private theorem evalHornerCong (σ : String → Int) (s t : Termino) (xs : List Termino)
    (e : s.eval σ=t.eval σ) : (horner s xs).eval σ = (horner t xs).eval σ := by
  induction xs generalizing s t with
  | nil => exact e
  | cons x xs ih =>
    exact ih (add (mul s N) x) (add (mul t N) x) (by simp only [evMul,evAdd,e])

theorem puertosDelCrudo (σ : String → Int) : puertoL.eval σ = V σ 3098 ∧ puertoP.eval σ = V σ 3274 := by
  obtain ⟨hl,hr,il,ir⟩ := puertosCrudos
  have l := (valorCrudo σ puertoL 3797 (by decide) hl).trans (eval_crudo_eq_json σ 3797 (by decide))
  have r := (valorCrudo σ puertoPCrudo 3977 (by decide) hr).trans (eval_crudo_eq_json σ 3977 (by decide))
  have ajusta : puertoP.eval σ = puertoPCrudo.eval σ :=
    evalHornerCong σ _ _ _ (by simp [cero])
  exact ⟨il ▸ l, ajusta.trans (ir ▸ r)⟩

theorem ladosDelCrudo (σ : String → Int) (i : Nat) (hi : i<378) :
    (extremosPrefijo i).1.eval σ = V σ (salidasJSON.leer i).1 ∧
    (extremosPrefijo i).2.eval σ = V σ (salidasJSON.leer i).2 := by
  have h := todos_correcto 9 0 i tablaCruda (by omega) (by omega)
  simp only [hi,ite_true,extremosOK,Bool.and_eq_true] at h
  have hh : i<424 := by omega
  have bounds := todos_correcto 9 0 i tabla_pares (by omega) (by omega)
  simp only [hh,ite_true,cotejaPar,decide_eq_true_eq] at bounds
  exact ⟨(valorCrudo _ _ _ bounds.1 h.1).trans (extremos σ i hh).1,
    (valorCrudo _ _ _ bounds.2.1 h.2).trans (extremos σ i hh).2⟩

#print axioms tablaCruda
#print axioms puertosDelCrudo
#print axioms ladosDelCrudo
end H12.Prefijo
