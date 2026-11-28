import SemPre104
namespace H22.Pistas.Operacion
open H22.Pistas.Filas H22.Pistas.Sem
open H2.FilaE (Bloque normales bandas)
open H21.Fichas (bloque)
open H2.Banco40 (norte actualiza accionCorrecta)
open H100.Interprete (Banco pon)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

def norteCola (k : Nat → Nat) (b : Banco) :=
  normales (bloque (k 0) (b 0)).2 ++ bandas (Anchos.tramo k b 1 39)
def cabBit (k : Nat → Nat) (b : Banco) := (bloque (k 0) (b 0)).1
def fila (k : Nat → Nat) (p : Nat) (b : Banco) :=
  (Anchos.filaEstado k ⟨p,b⟩).map vNuevo

theorem forma (k : Nat → Nat) (p : Nat) (b : Banco) :
    fila k p b=(7+2*p+(cabBit k b).toNat)::(norteCola k b).map vNuevo := by
  change vNuevo (5+2*p+(cabBit k b).toNat)::(norteCola k b).map vNuevo=_
  unfold vNuevo
  rw [if_neg (show 5+2*p+(cabBit k b).toNat≠0 by omega)]
  congr 1 <;> omega

theorem colaNo (k : Nat → Nat) (b : Banco) : norteCola k b≠[] := by
  unfold norteCola
  simp [Anchos.tramo,bandas,H2.FilaE.marcado]

theorem cotasCola (k : Nat → Nat) (b : Banco) (x : Nat) (h : x∈norteCola k b) : 0<x ∧ x≤4 := by
  rcases List.mem_append.mp h with n|z
  · exact H2.Escaner.norteNormal _ _ n
  · exact H2.Escaner.norteBanda _ _ z

theorem colaAlta (k : Nat → Nat) (b : Banco) (v : Nat) (hv : v∈(norteCola k b).map vNuevo) : 3≤v ∧ v≤6 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  have h := cotasCola k b x hx
  simp [vNuevo,Nat.ne_of_gt h.1]; omega

theorem positivosFila (k : Nat → Nat) (pc : Nat) (b : Banco) :
    ∀ x∈Anchos.filaEstado k ⟨pc,b⟩, 0<x := by
  intro x h
  change x∈(5+2*pc+(cabBit k b).toNat)::norteCola k b at h
  rcases List.mem_cons.mp h with eq|hc
  · omega
  · exact (cotasCola _ _ x hc).1

@[simp] theorem inversaV (n : Nat) : vAnt (vNuevo n)=n := by
  by_cases h : n=0 <;> simp [vAnt,vNuevo,h]

@[simp] theorem bajaLista (l : List Nat) : (l.map vNuevo).map vAnt=l := by
  induction l <;> simp_all

private theorem surValido : H22.Pistas.Campos.tabla.all (fun f => decide (vNuevo (vAnt f.sur)=f.sur))=true := by decide
theorem subeSur {ini ns ys fin} (l : Barrido ini ns ys fin) : (ys.map vAnt).map vNuevo=ys := by
  induction l with
  | borde => rfl
  | @paso w e n s ns ss fin h _ ih =>
    have u : vNuevo (vAnt s)=s := of_decide_eq_true (List.all_eq_true.mp surValido _ h)
    simpa only [List.map_cons,u,ih]

theorem pasoHistorico {pc k b ys} (hpc : pc<213) (c : Anchos.Cabe k b)
    (l : Barrido 124 (fila k pc b) ys 124) :
    (∃ t, H100.Interprete.Paso ⟨pc,b⟩ t ∧ Anchos.Cabe k t.reg ∧ ys=fila k t.pc t.reg) ∨ pc=211 := by
  have h : ∀ v∈fila k pc b, 3≤v ∧ v≤432 := by
    rw [forma]
    intro x hx
    rcases List.mem_cons.mp hx with eq|bb
    · have lim : (cabBit k b).toNat≤1 := by cases cabBit k b <;> decide
      omega
    · have hh := colaAlta _ _ _ bb; omega
  have a := filaAntigua l h rfl
  unfold fila at a
  rw [bajaLista] at a
  rcases Anchos.filaImplica hpc c a with ⟨t,ht,ct,en⟩|⟨pc,_⟩
  · exact Or.inl ⟨t,ht,ct,(subeSur l).symm.trans (congrArg (List.map vNuevo) en)⟩
  · exact Or.inr pc

theorem haceHistorico {k : Nat → Nat} {s t : H100.Interprete.Estado} (hp : s.pc<213)
    (c : Anchos.Cabe k s.reg) (ct : Anchos.Cabe k t.reg) (st : H100.Interprete.Paso s t) :
    Barrido 124 (fila k s.pc s.reg) (fila k t.pc t.reg) 124 :=
  extiendeNormal (Anchos.filaDePaso hp c ct st) (positivosFila k t.pc t.reg)

private theorem focoCola (k : Nat → Nat) (b : Banco) (r : Nat) (hr : r<40) :
    (H2.Banco40.cabeza (Anchos.foco k b r)).1=cabBit k b ∧
     norte (Anchos.foco k b r)=norteCola k b := by
  have u := congrArg (H21.Fichas.colores 0) (Anchos.bancoFoco k b r hr)
  change (5+2*0+(H2.Banco40.cabeza (Anchos.foco k b r)).1.toNat)::norte (Anchos.foco k b r)=
      (5+2*0+(cabBit k b).toNat)::norteCola k b at u
  obtain ⟨head,tail⟩ := List.cons.inj u
  exact ⟨by cases r <;> rfl,tail⟩

theorem accionFoco (k : Nat → Nat) (b : Banco) (r : Nat) (hr : r<40)
    (m : Fin 3) (dst : Nat) :
    H2.Operacion.accion m r dst (cabBit k b) (norteCola k b)=actualiza m dst (Anchos.foco k b r) := by
  obtain ⟨hc,ht⟩ := focoCola k b r hr
  have l : (H2.Banco40.banco (Anchos.foco k b r)).length=40 := by
    rw [Anchos.bancoFoco k b r hr,Anchos.longitudTramo]
  simpa only [Anchos.regFoco,hc,ht] using accionCorrecta m dst _ l

theorem preludeSonido {s : Estado} {k : Nat → Nat} {ys} (p : 213≤s.pc) (q : s.pc<226)
    (c : Anchos.Cabe k (banco4 s)) (l : Barrido 124 (fila k s.pc (banco4 s)) ys 124) :
    (paso s).pc<226 ∧ Anchos.Cabe k (banco4 (paso s)) ∧ ys=fila k (paso s).pc (banco4 (paso s)) := by
  let i : Fin 13 := ⟨s.pc-213,by omega⟩
  have pc : s.pc=213+i.val := by dsimp [i]; omega
  rw [forma,show 7+2*s.pc=433+2*i.val by omega] at l
  obtain ⟨m,r,dst,mem,act⟩ := CabPre.acciones i _ l (by simpa using colaNo k (banco4 s)) (colaAlta k (banco4 s)) rfl
  have lim : r<4 ∧ dst<226 := of_decide_eq_true (List.all_eq_true.mp (alcance i) _ mem)
  rw [bajaLista,accionFoco _ _ _ (by omega)] at act
  obtain ⟨v,cap,ef,ss⟩ := (Anchos.actualizaFoco k _ r (by omega) (c r (by omega)) m dst _).mp act
  have es := (coincide i s pc).trans (especifica _ _ mem ef)
  have bp := bancoAsigna (s:=s) (v:=v) (dst:=dst) lim.1
  rw [es,bp]
  change dst<226 ∧ _ ∧ ys=fila k dst _
  refine ⟨lim.2,?_,(subeSur l).symm.trans (congrArg (List.map vNuevo) ss)⟩
  intro j hj
  by_cases eq : j=r <;> simp [pon,eq,cap,c j hj]

theorem preludeCompleto {s : Estado} {k : Nat → Nat} (p : 213≤s.pc) (q : s.pc<226)
    (c : Anchos.Cabe k (banco4 s)) (cs : Anchos.Cabe k (banco4 (paso s))) :
    Barrido 124 (fila k s.pc (banco4 s)) (fila k (paso s).pc (banco4 (paso s))) 124 := by
  let i : Fin 13 := ⟨s.pc-213,by omega⟩
  have pc : s.pc=213+i.val := by dsimp [i]; omega
  obtain ⟨m,r,dst,v,mem,ef,eq⟩ := construye s H22.Pistas.Literal.pre[i.val]!
  have lim : r<4 ∧ dst<226 := of_decide_eq_true (List.all_eq_true.mp (alcance i) _ mem)
  have es := (coincide i s pc).trans eq
  have bp := bancoAsigna (s:=s) (v:=v) (dst:=dst) lim.1
  rw [es,bp] at cs ⊢
  change Barrido 124 (fila k s.pc (banco4 s)) (fila k dst _) 124
  have hc : v<2^(k r+1) := by simpa [pon] using cs r (by omega)
  have act := (Anchos.actualizaFoco k (banco4 s) r (by omega) (c _ (by omega)) m dst _).mpr ⟨v,hc,ef,rfl⟩
  rw [←accionFoco _ _ _ (by omega)] at act
  rw [forma k s.pc,show 7+2*s.pc=433+2*i.val by omega]
  exact CabPre.realiza i _ (colaNo k (banco4 s)) (cotasCola k (banco4 s))
      (positivosFila k dst (pon (banco4 s) r v)) m r dst mem act

#print axioms pasoHistorico
#print axioms preludeSonido
#print axioms preludeCompleto
end H22.Pistas.Operacion
