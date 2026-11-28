import H2RegistroTabla

namespace H2.Registros
open H12.Aristas H100.Interprete H11.Trayectoria H11.Balance H100.Circuito
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem incBit (m : Fin 8) (n : Nat) (h : cabe m n) :
    (imgInc m).testBit (clase (n+1))=true := by
  have caso0 : ∀ m : Fin 8, m.val.testBit 0=true → (imgInc m).testBit 1=true := by decide
  have caso1 : ∀ m : Fin 8, m.val.testBit 1=true → (imgInc m).testBit 2=true := by decide
  have caso2 : ∀ m : Fin 8, m.val.testBit 2=true → (imgInc m).testBit 2=true := by decide
  rcases n with _|n
  · exact caso0 m h
  rcases n with _|n
  · exact caso1 m h
  · exact caso2 m (by simpa [cabe,clase,Nat.min_def] using h)

theorem decBit (m : Fin 8) (n : Nat) (hp : 0<n) (h : cabe m n) :
    (imgDec m).testBit (clase (n-1))=true := by
  have caso1 : ∀ m : Fin 8, m.val.testBit 1=true → (imgDec m).testBit 0=true := by decide
  have caso2 : ∀ m : Fin 8, m.val.testBit 2=true → (imgDec m).testBit 1=true := by decide
  have caso3 : ∀ m : Fin 8, m.val.testBit 2=true → (imgDec m).testBit 2=true := by decide
  rcases n with _|n
  · omega
  rcases n with _|n
  · exact caso1 m h
  rcases n with _|n
  · exact caso2 m h
  · rw [show clase (n+1+1+1-1)=2 by unfold clase; omega]
    exact caso3 m (by simpa [cabe,clase,Nat.min_def] using h)

theorem conserva {s t : Estado} (hs : inv s) (h : Paso s t) : inv t := by
  obtain ⟨j,hj,hor,hd,op⟩ := (pasoLiteral s t hs.1).mp h
  let a := arista j
  change a.origen=s.pc at hor
  change a.destino=t.pc at hd
  change H11.Balance.paso a.op s.reg t.reg at op
  have ca := List.all_eq_true.mp cotasTabla (arista j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  simp only [acotada,Bool.and_eq_true] at ca
  have reglim : (match a.op with | .salto => true | .inc i | .dec i | .cero i => decide (i<40))=true := ca.2
  have pre (r : Nat) (hr : r<40) : cabe (mascara a.origen r) (s.reg r) := hor ▸ hs.2 r hr
  have hab : habil a=true := by
    unfold habil
    cases ho : a.op with
    | salto | inc => rfl
    | cero i =>
      simp [ho,H11.Balance.paso] at reglim op
      simpa [cabe,op.1,clase] using pre i reglim
    | dec i =>
      simp [ho,H11.Balance.paso] at reglim op
      have hh := pre i reglim
      have hp := op.1
      unfold cabe clase at hh
      rcases Nat.eq_or_lt_of_le (show 1≤s.reg i by omega) with eq|gr
      · simp [←eq] at hh
        simp [hh]
      · simp [Nat.min_eq_right (show 2≤s.reg i by omega)] at hh
        simp [hh]
  refine ⟨hd ▸ limiteDestino hj,?_⟩
  intro r hr
  have tab := List.all_eq_true.mp tabla j hj
  change (!habil a || _)=true at tab
  simp only [hab,Bool.not_true,Bool.false_or] at tab
  have eq := of_decide_eq_true (List.all_eq_true.mp tab r (List.mem_range.mpr hr))
  change nueva a r ||| (mascara a.destino r).val = (mascara a.destino r).val at eq
  have img : (nueva a r).testBit (clase (t.reg r))=true := by
    cases ho : a.op with
    | salto =>
      simp [ho,H11.Balance.paso] at op
      simpa [cabe,nueva,ho,op] using pre r hr
    | cero i =>
      simp [ho,H11.Balance.paso] at op
      by_cases hri : r=i
      · subst r; simp [nueva,ho,op.2,op.1,clase]
      · simpa [cabe,nueva,ho,hri,op.2] using pre r hr
    | inc i =>
      simp [ho,H11.Balance.paso] at op
      by_cases hri : r=i
      · subst r; simpa [nueva,ho,op] using incBit _ _ (pre i hr)
      · simpa [cabe,nueva,ho,hri,op] using pre r hr
    | dec i =>
      simp [ho,H11.Balance.paso] at op
      by_cases hri : r=i
      · subst r; simpa [nueva,ho,op.2] using decBit _ _ op.1 (pre i hr)
      · simpa [cabe,nueva,ho,hri,op.2] using pre r hr
  unfold cabe
  rw [←hd]
  have bits := congrArg (fun x : Nat => x.testBit (clase (t.reg r))) eq
  simpa [Nat.testBit_or,img] using bits.symm

def finales : List Nat := [0,2,3,4,5,6,7,8,12,13,22,29,30,33,34,35,37]
theorem registrosCero {e p : Nat} (he : 0<e) (hp : 0<p) (b : Banco)
    (h : Llega ⟨0,H12.Aristas.inicial e p⟩ ⟨211,b⟩) (r : Nat) (hr : r∈finales) : b r=0 := by
  have base : inv ⟨0,H12.Aristas.inicial e p⟩ := by
    refine ⟨by change 0<213; decide,?_⟩
    intro i hi
    have posm : ∀ j : Fin 2, (mascara 0 j.val).val=6 := by decide
    have cerom : ∀ j : Fin 40, 2≤j.val → (mascara 0 j.val).val=1 := by decide
    change cabe (mascara 0 i) (H12.Aristas.inicial e p i)
    unfold cabe H12.Aristas.inicial clase
    have seis (x : Nat) (hx : 0<x) : Nat.testBit 6 (min x 2)=true := by
      by_cases u : x=1
      · subst x; decide
      · rw [Nat.min_eq_right (show 2≤x by omega)]; decide
    by_cases a : i=0
    · subst i
      change (mascara 0 0).val.testBit (min e 2)=true
      rw [show (mascara 0 0).val=6 from posm ⟨0,by decide⟩]
      exact seis e he
    by_cases c : i=1
    · subst i
      change (mascara 0 1).val.testBit (min p 2)=true
      rw [show (mascara 0 1).val=6 from posm ⟨1,by decide⟩]
      exact seis p hp
    · rw [cerom ⟨i,hi⟩ (by dsimp; omega)]; simp [a,c]
  have hereda {u v : Estado} (hh : Llega u v) : inv u → inv v := by
    induction hh with
    | id => exact id
    | mas step _ ih => exact fun hs => ih (conserva hs step)
  have tablaFin : finales.all (fun r => decide (r<40 ∧ (mascara 211 r).val=1))=true := by decide
  have ⟨bound,mask⟩ := of_decide_eq_true (List.all_eq_true.mp tablaFin r hr)
  have hb := (hereda h base).2 r bound
  change (mascara 211 r).val.testBit (min (b r) 2)=true at hb
  rw [mask] at hb
  by_cases h0 : b r=0
  · exact h0
  by_cases h1 : b r=1
  · simp [h1,show Nat.testBit 1 1=false by decide] at hb
  · simp [Nat.min_eq_right (show 2≤b r by omega),show Nat.testBit 1 2=false by decide] at hb

#print axioms registrosCero

theorem paqueteCero {e p d n : Nat} (he : 0<e) (hp : 0<p) {M X V u : Nat → Nat}
    (h : Paquete e p d n M X V u) (r : Nat) (hr : r∈finales) : u r=0 := by
  obtain ⟨m,ini,rango,pref,corte,alto,bal⟩ := h
  obtain ⟨f,elige,hab⟩ := H11.REGSublistas.caminoEntero d n 0 211 ids M arista 0 X V u
    (H12.Aristas.inicial e p) m ini rango pref corte alto
  have miembros (i : Nat) (hi : i<n) : f i ∈ ids := by
    have sel := elige i hi
    have hm : f i ∈ ids.filter (fun j => H11.REGDigitos.seleccion (2^(d+1)) M j i) := by
      rw [sel]; simp
    exact (List.mem_filter.mp hm).1
  have ej := cadenaDeEjecucion miembros (hab.mp bal)
  have fin := registrosCero he hp _ ej r hr
  have corr := (H11.REGDigitos.corte (2^(d+1)) n (X r) (V r) (u r)
    (Nat.two_pow_pos _) (rango r) (pref r) (corte r)).2
  exact corr.trans fin

theorem testigoCero {e p : Nat} (he : 0<e) (hp : 0<p) (w : Fin 593 → Int)
    (hw : ∀ j,0<w j) (cs : satisface json salidasJSON (H12.Corte.Asignacion e p w))
    (r : Nat) (hr : r∈finales) :
    w ⟨322+5*r,by simp [finales] at hr; omega⟩=1 := by
  obtain ⟨d,n,paquete⟩ := paqueteDelJSON e p he hp w hw cs
  have eq := paqueteCero he hp paquete r hr
  have bound : r<40 := by simp [finales] at hr; omega
  let σ := H12.Corte.Asignacion (e:Int) (p:Int) w
  change leeX σ 2 r=0 at eq
  simp only [leeX,bound,ite_eq_left,H12.Prefijo.x] at eq
  have hoja := H12.Corte.hoja (e:Int) (p:Int) w (322+5*r+2) (by omega) (by omega)
  change H12.Prefijo.V σ (322+5*r+2)=_ at hoja
  rw [hoja] at eq
  have idw : (⟨322+5*r+2-2,by omega⟩ : Fin 593)=⟨322+5*r,by omega⟩ := Fin.ext (by dsimp; omega)
  rw [idw] at eq
  have := hw ⟨322+5*r,by omega⟩
  omega

#print axioms paqueteCero
#print axioms testigoCero
end H2.Registros
