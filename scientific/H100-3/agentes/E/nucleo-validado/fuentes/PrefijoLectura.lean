import PrefijoBase
import PrefijoHorner

namespace H12.Prefijo
open H100.Circuito
open H12.Aristas (ids arista)

private theorem cte (σ : String → Int) (i z : Nat) (h : json i = .cte z) : V σ i = (z:Int) := by
  rw [show V σ i = (json i).eval σ (valor json σ) from valor_ec _ _ _ (json_ordenado i),h]
  rfl
@[simp] theorem v0 (σ : String → Int) : V σ 595 = 0 := cte σ _ _ (by rfl)
@[simp] theorem v1 (σ : String → Int) : V σ 596 = 1 := cte σ _ _ (by rfl)
@[simp] theorem v2 (σ : String → Int) : V σ 597 = 2 := cte σ _ _ (by rfl)
@[simp] theorem v315 (σ : String → Int) : V σ 598 = 315 := cte σ _ _ (by rfl)

@[simp] theorem evHoja (σ : String → Int) (i : Nat) : (Termino.hilo i).eval σ = V σ i := rfl
@[simp] theorem evAdd (σ : String → Int) (u v : Termino) : (add u v).eval σ=u.eval σ+v.eval σ := rfl
@[simp] theorem evSub (σ : String → Int) (u v : Termino) : (sub u v).eval σ=u.eval σ-v.eval σ := rfl
@[simp] theorem evMul (σ : String → Int) (u v : Termino) : (mul u v).eval σ=u.eval σ*v.eval σ := rfl
@[simp] theorem evBase (σ : String → Int) : base.eval σ = b σ := by simp [base,b,dos]
@[simp] theorem evMasc (σ : String → Int) (j : Nat) : (mascara j).eval σ = m σ j := by simp [mascara,m,uno]
@[simp] theorem evReg (σ : String → Int) (r k : Nat) : (registro r k).eval σ = V σ (322+5*r+k) := rfl
@[simp] theorem evDato (σ : String → Int) (r k : Nat) : (dato r k).eval σ = x σ r k := by simp [dato,x,uno]
@[simp] theorem evInicial (σ : String → Int) (r : Nat) : (inicial r).eval σ = entrada σ r := by
  by_cases h : r=0 <;> by_cases k : r=1 <;> simp [inicial,entrada,h,k,cero]

private theorem suma_aux (σ : String → Int) (xs : List Nat) (s : Termino) :
    ((xs.map mascara).foldl add s).eval σ = s.eval σ + total σ xs := by
  induction xs generalizing s with
  | nil => simp [total]
  | cons j xs ih => simpa [total,Int.add_assoc] using ih (add s (mascara j))

@[simp] theorem evSuma (σ : String → Int) (xs : List Nat) : (sumaM xs).eval σ = total σ xs := by
  simp [sumaM,suma_aux,cero]

private theorem evCuadradas (σ : String → Int) (t : Termino) (k : Nat) :
    (cuadradas t k).eval σ = (t.eval σ)^(2^k) := by
  induction k with
  | zero => simp [cuadradas,Int.pow_one]
  | succ k ih => simp only [cuadradas,evMul,ih,←Int.pow_add,Nat.pow_succ,Nat.mul_two]

@[simp] theorem ev315 (σ : String → Int) : potencia315.eval σ = (V σ 3)^315 := by
  change (mul (mul (mul (mul (mul (mul uno (cuadradas N 0)) (cuadradas N 1))
    (cuadradas N 3)) (cuadradas N 4)) (cuadradas N 5)) (cuadradas N 8)).eval σ = _
  simp only [evMul,evCuadradas,uno,N,evHoja,v1,Int.one_mul,←Int.pow_add]

private theorem evHorner (σ : String → Int) (s : Termino) (xs : List Termino) :
    (horner s xs).eval σ = hornerZ (V σ 3) (s.eval σ) (xs.map (Termino.eval σ)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons d xs ih => exact ih (add (mul s N) d)

theorem lecturaFormulas (σ : String → Int) :
    puertoL.eval σ = hornerZ (V σ 3) 0 (secI σ) ∧
    puertoP.eval σ = hornerZ (V σ 3) (fprohib σ*V σ 522) (secD σ) := by
  constructor
  · simp [puertoL,evHorner,letrasIzq,secI,List.map_flatMap,List.map_map,Function.comp_def,cero]
  · simp [puertoP,evHorner,mascarasRegistro,secD,List.map_flatMap,b,
      prohibido,fprohib,K,N,R,T,uno]

private def eqF (σ : String → Int) (i : Nat) :=
  (extremosPrefijo i).1.eval σ = (extremosPrefijo i).2.eval σ

private theorem cal0 (σ : String → Int) : eqF σ 0 ↔ V σ 3=b σ*V σ 4 := by
  simp [eqF,extremosPrefijo,N,T,b]
private theorem cal1 (σ : String → Int) : eqF σ 1 ↔ V σ 5*(b σ-1)=V σ 3-1 := by
  simp [eqF,extremosPrefijo,R,N,uno,b]
private theorem cal2 (σ : String → Int) : eqF σ 2 ↔ b σ-((315+V σ 0)+V σ 1)=V σ 6 := by
  simp [eqF,extremosPrefijo,b]
private theorem cal3 (σ : String → Int) : eqF σ 3 ↔ total σ ids=V σ 5-V σ 4 := by
  simp [eqF,extremosPrefijo,K,R,T]
private theorem cal377 (σ : String → Int) :
    eqF σ 377 ↔ (V σ 3-1)*V σ 522=(V σ 3)^315-1 := by
  simp [eqF,extremosPrefijo,N,uno]
private theorem etiqueta (σ : String → Int) (l : Nat) (hl : l<213) :
    eqF σ (l+4) ↔ total σ (desde l)+(if l=211 then V σ 4 else 0) =
      b σ*total σ (hacia l)+(if l=0 then 1 else 0) := by
  have eq : extremosPrefijo (l+4) = control l := by
    simp [extremosPrefijo,show l+4<217 by omega]
  unfold eqF
  rw [eq]
  by_cases ha : l=211 <;> by_cases hb : l=0 <;> simp [control,ha,hb,cero,uno,T,b]

private theorem deReg (σ : String → Int) (r k : Nat) (hr : r<40) (hk : k<4) :
    eqF σ (217+4*r+k) ↔
      (filaRegistro r k).1.eval σ = (filaRegistro r k).2.eval σ := by
  have eq : extremosPrefijo (217+4*r+k) = filaRegistro r k := by
    simp [extremosPrefijo,show 217+4*r+k ≠ 1 by omega,show 217+4*r+k ≠ 2 by omega,
      show 217+4*r+k ≠ 3 by omega,show ¬217+4*r+k < 217 by omega,show 217+4*r+k < 377 by omega,
      show (217+4*r+k-217)/4=r by omega,show (217+4*r+k-217)%4=k by omega]
  simp [eqF,eq]

theorem perfil_iff (σ : String → Int) : CumplePrefijo σ ↔ Perfil σ := by
  constructor
  · intro h
    refine ⟨(cal0 σ).mp (h 0 (by decide)), (cal1 σ).mp (h 1 (by decide)),
      (cal2 σ).mp (h 2 (by decide)), (cal3 σ).mp (h 3 (by decide)),
      fun l hl => (etiqueta σ l hl).mp (h _ (by omega)),?_,?_,?_,?_,
      (cal377 σ).mp (h 377 (by decide))⟩
    all_goals intro r hr
    · simpa [filaRegistro,T] using (deReg σ r 0 hr (by decide)).mp (h _ (by omega))
    · simpa [filaRegistro,T] using (deReg σ r 1 hr (by decide)).mp (h _ (by omega))
    · simpa [filaRegistro,N] using (deReg σ r 2 hr (by decide)).mp (h _ (by omega))
    · simpa [filaRegistro,b] using (deReg σ r 3 hr (by decide)).mp (h _ (by omega))
  · intro h i hi
    change eqF σ i
    by_cases c0 : i=0
    · exact c0 ▸ (cal0 σ).mpr h.producto
    by_cases c1 : i=1
    · exact c1 ▸ (cal1 σ).mpr h.rectangulo
    by_cases c2 : i=2
    · exact c2 ▸ (cal2 σ).mpr h.ancho
    by_cases c3 : i=3
    · exact c3 ▸ (cal3 σ).mpr h.particion
    by_cases cl : i<217
    · have e : i = (i-4)+4 := by omega
      exact e ▸ (etiqueta σ (i-4) (by omega)).mpr (h.etiquetas _ (by omega))
    by_cases last : i=377
    · exact last ▸ (cal377 σ).mpr h.banda
    let r := (i-217)/4
    let k := (i-217)%4
    have hr : r<40 := by dsimp [r]; omega
    have hk : k<4 := by dsimp [k]; omega
    have e : i = 217+4*r+k := by dsimp [r,k]; omega
    rw [e,deReg σ r k hr hk]
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with h0|h1|h2|h3
    · simpa [h0,filaRegistro,T] using h.corte r hr
    · simpa [h1,filaRegistro,T] using h.cotaV r hr
    · simpa [h2,filaRegistro,N] using h.cotaX r hr
    · simpa [h3,filaRegistro,b] using h.actualiza r hr

#print axioms lecturaFormulas
#print axioms perfil_iff
end H12.Prefijo
