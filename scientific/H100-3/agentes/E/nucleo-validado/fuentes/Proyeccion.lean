import SufijoPositivo

namespace H12.Proyeccion
open H100.Circuito H100.Circuito.Sufijo H12.Corte H12.SufijoPositivo

def completaConUnos (u : Fin 521 → Int) (j : Fin 593) : Int :=
  if h : j.val < 521 then u ⟨j.val,h⟩ else 1

def recorta (w : Fin 593 → Int) (j : Fin 521) := w ⟨j.val,by omega⟩

def Aritmetica (σ : String → Int) : Prop :=
  let L := W σ 3098
  let P := W σ 3274
  let N := W σ 3
  0≤L ∧ 0≤P ∧ 0<N ∧ L.toNat &&& P.toNat=0 ∧
    ∃ Q : Nat, 0<Q ∧ 2^(L.toNat+P.toNat+1)=N.toNat*Q

def Reducida (e p : Int) : Prop :=
  ∃ u : Fin 521 → Int, (∀ j, 0<u j) ∧
    let σ := Asignacion e p (completaConUnos u)
    Prefijo σ ∧ Aritmetica σ

private theorem transporte (s t : String → Int) (h : ∀ i < 523, W s i=W t i) :
    Aritmetica s ↔ Aritmetica t := by
  simp only [Aritmetica, conserva s t h 3098 (by decide), conserva s t h 3274 (by decide),
    h 3 (by decide)]

theorem proyecta (e p : Int) : admite json salidasJSON e p → Reducida e p := by
  rintro ⟨w,hw,hs⟩
  let σ := Asignacion e p w
  let τ := Asignacion e p (completaConUnos (recorta w))
  have igual : ∀ i<523, W σ i = W τ i := mismasHojas e p w _ (by
    intro j hj
    simp [completaConUnos,recorta,hj])
  refine ⟨recorta w,fun j => hw _,(conservaPrefijo σ τ igual).mp (fun i hi => hs i (by omega)),
    (transporte σ τ igual).mp ?_⟩
  have pos (i : Nat) (lo : 2≤i) (hi : i<595) : 0<W σ i := by
    rw [hoja e p w i lo hi]
    exact hw _
  obtain ⟨hl,hr⟩ := signosPuertos σ hs pos
  obtain ⟨hg,hb⟩ := bitsSinHipotesisDeSigno e p w hw hs
  have h4 : finales σ := ⟨hs 420 (by decide),hs 421 (by decide),hs 422 (by decide),hs 423 (by decide)⟩
  have hd := ((digito σ).mp h4).2.2.2
  have n := pos 3 (by decide) (by decide)
  have q := pos 594 (by decide) (by decide)
  refine ⟨hl,hr,n,hb,(W σ 594).toNat,by omega,?_⟩
  change (W σ 523).toNat = _ at hg
  rw [←hg,hd, Int.toNat_mul (by omega) (by omega)]

theorem extiende (e p : Int) : Reducida e p → admite json salidasJSON e p := by
  rintro ⟨u,hu,hpre,hl,hr,hn,hb,Q,hq,hd⟩
  let w := completaConUnos u
  let σ := Asignacion e p w
  obtain ⟨d,hc⟩ := fabrica (W σ 3098).toNat (W σ 3274).toNat (W σ 3).toNat Q hq hb hd
  let τ := nueva e p w d
  have eqh : ∀ i<523, W σ i=W τ i := mismasHojas e p w _ (fijas w d)
  have hl' : 0 ≤ W σ 3098 := hl
  have hr' : 0 ≤ W σ 3274 := hr
  have hn' : 0 ≤ W σ 3 := Int.le_of_lt hn
  rw [Int.toNat_of_nonneg hl',Int.toNat_of_nonneg hr',Int.toNat_of_nonneg hn',
      conserva σ τ eqh 3098 (by decide),conserva σ τ eqh 3274 (by decide),eqh 3 (by decide)] at hc
  obtain ⟨b,h,v,f⟩ := cumpleFilas e p w d hc
  refine ⟨pegar w d,positiva w d ?_,todasFilas τ ((conservaPrefijo σ τ eqh).mp hpre) b h v f⟩
  intro j hj
  simpa only [w,completaConUnos,dite_eq_left hj] using hu ⟨j.val,hj⟩

theorem equivalencia (e p : Int) : admite json salidasJSON e p ↔ Reducida e p :=
  ⟨proyecta e p,extiende e p⟩

#print axioms proyecta
#print axioms extiende
#print axioms equivalencia
end H12.Proyeccion
