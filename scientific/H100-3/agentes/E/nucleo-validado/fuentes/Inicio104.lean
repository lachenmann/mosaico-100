import Filas104
import Celdas104
import A21Techo

namespace H22.Pistas.Inicio
open H2.FichasE H22.Pistas.Campos H22.Pistas.Literal H22.Pistas.Filas

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

def rawZ (ls : List Nat) := ls.flatMap (fun n => List.replicate (n+1) 0)
def colorZ (ls : List Nat) := ls.flatMap (fun n => 5::List.replicate n 3)
def crudo (bs : List Bool) := bs.map Bool.toNat
def normal (bs : List Bool) := bs.map (fun b => 3+b.toNat)

private def caso (f : Ficha) : Prop :=
  f.norte≤1 →
  (f.oeste=0 ∧ f.este=125 ∧ f.sur=433+f.norte) ∨
  (125≤f.oeste ∧ f.oeste≤164 ∧
    ((f.sur=3+f.norte ∧ (f.oeste=125 ∨ f.norte=0) ∧
       (f.este=f.oeste ∨ (f.oeste=164 ∧ f.este=124))) ∨
     (f.sur=5 ∧ f.norte=0 ∧ f.oeste<164 ∧
       (f.este=f.oeste+1 ∨ (f.oeste=163 ∧ f.este=124)))))

private instance (f : Ficha) : Decidable (caso f) := by unfold caso; infer_instance
private theorem tablaCaso : tabla.all (fun f => decide (caso f))=true := by decide

private theorem deTabla {o e n s : Nat} (h : (⟨o,e,n,s⟩ : Ficha)∈tabla) (hn : n≤1) :
    (o=0 ∧ e=125 ∧ s=433+n) ∨ (125≤o ∧ o≤164 ∧
    ((s=3+n ∧ (o=125 ∨ n=0) ∧ (e=o ∨ (o=164 ∧ e=124))) ∨
     (s=5 ∧ n=0 ∧ o<164 ∧ (e=o+1 ∨ (o=163 ∧ e=124))))) :=
  (of_decide_eq_true (List.all_eq_true.mp tablaCaso _ h) : caso _) hn

private theorem finalVacio {ns ss : List Nat} (h : Barrido 124 ns ss 124)
    (bits : ∀ n∈ns,n≤1) : ns=[] ∧ ss=[] := by
  cases h with
  | borde => exact ⟨rfl,rfl⟩
  | paso hf _ => rcases deTabla hf (bits _ (by simp)) with h|h <;> omega

private def Suf (k : Nat) (ns ss : List Nat) : Prop :=
  ∃ bs : List Bool, ∃ ls : List Nat, ls.length=39-k ∧ (k≠0 → ∀ b∈bs,b=false) ∧
    ns=crudo bs++rawZ ls ∧ ss=normal bs++colorZ ls

private theorem sufijo {ini fin : Nat} {ns ss : List Nat} (b : Barrido ini ns ss fin)
    (bits : ∀ n∈ns,n≤1) (fin124 : fin=124) (k : Nat) (ki : ini=125+k) (hk : k≤39) : Suf k ns ss := by
  induction b generalizing k with
  | borde => omega
  | @paso w e n s ns ss fin hf tail ih =>
    have nn := bits n (by simp)
    have bt : ∀ n∈ns,n≤1 := fun x hx => bits x (by simp [hx])
    rcases deTabla hf nn with hh | ⟨_,_,hr⟩
    · omega
    rcases hr with ⟨hs,hcop,he⟩ | ⟨hs,hn,hw,he⟩
    · let a := decide (n=1)
      have ea : a.toNat=n := by by_cases h : n=1 <;> simp [a,h] <;> omega
      have az : k≠0 → a=false := by
        intro hh
        have nz : n=0 := by omega
        simp [a,nz]
      have st : Suf k ns ss := by
        rcases he with eq | ⟨wk,eq⟩
        · exact ih bt fin124 k (by omega) hk
        · subst fin; subst e
          obtain ⟨hns,hss⟩ := finalVacio tail bt
          exact ⟨[],[],by simp; omega,by simp,by simpa [crudo,rawZ],by simpa [normal,colorZ]⟩
      obtain ⟨bs,ls,ln,hzero,raw,col⟩ := st
      refine ⟨a::bs,ls,ln,?_,?_,?_⟩
      · intro h x mem
        rcases List.mem_cons.mp mem with rfl|hx
        · exact az h
        · exact hzero h x hx
      · simp [crudo,ea,raw]
      · simp [normal,ea,hs,col]
    · have st : Suf (k+1) ns ss := by
        rcases he with eq | ⟨wk,eq⟩
        · exact ih bt fin124 (k+1) (by omega) (by omega)
        · subst fin; subst e
          obtain ⟨hns,hss⟩ := finalVacio tail bt
          exact ⟨[],[],by simp; omega,by simp,by simpa [crudo,rawZ],by simpa [normal,colorZ]⟩
      obtain ⟨bs,ls,ln,hzero,raw,col⟩ := st
      have bs0 : bs=List.replicate bs.length false := by
        apply List.eq_replicate_iff.mpr
        exact ⟨rfl,hzero (by omega)⟩
      refine ⟨[],bs.length::ls,by simp; omega,by simp,?_,?_⟩
      · rw [raw]
        have e : crudo bs=List.replicate bs.length 0 := by
          conv => lhs; rw [bs0]
          simp [crudo]
        rw [e]; simp [rawZ,crudo,hn,List.replicate_succ]
      · rw [col]
        have e : normal bs=List.replicate bs.length 3 := by
          conv => lhs; rw [bs0]
          simp [normal]
        rw [e]; simp [normal,colorZ,hs]

theorem inicializa {ns ss : List Nat} (h : Barrido 0 ns ss 124)
    (bits : ∀ n∈ns,n≤1) :
    ∃ b : Bool, ∃ bs : List Bool, ∃ ls : List Nat, ls.length=39 ∧
      ns=crudo (b::bs)++rawZ ls ∧ ss=(433+b.toNat)::(normal bs++colorZ ls) := by
  cases h with
  | @paso _ e n s ns ss _ hf tail =>
    have nn := bits n (by simp)
    rcases deTabla hf nn with ⟨_,rfl,rfl⟩|hh
    · obtain ⟨bs,ls,ln,_,raw,col⟩ := sufijo tail (fun x hx => bits x (by simp [hx])) rfl 0 rfl (by decide)
      let a := decide (n=1)
      have ea : a.toNat=n := by by_cases h : n=1 <;> simp [a,h] <;> omega
      exact ⟨a,bs,ls,ln,by simp [crudo,ea,raw],by simp [ea,col]⟩
    · omega

#print axioms inicializa

private theorem copiaDesde (j : Fin 40) (a : Bool) (ok : j.val=0 ∨ a=false) :
    (⟨125+j.val,125+j.val,a.toNat,3+a.toNat⟩ : Ficha)∈desde j.val := by
  apply List.mem_append_left _
  apply List.mem_flatMap.mpr
  refine ⟨a.toNat,?_,List.mem_append_left _ (by simp)⟩
  by_cases z : j.val=0 <;> cases a <;> simp_all
private theorem corteDesde (j : Fin 39) :
    (⟨125+j.val,125+(j.val+1),0,5⟩ : Ficha)∈desde j.val := by
  apply List.mem_append_right _
  simp [j.isLt,show 125+(j.val+1)=126+j.val by omega]
private theorem tablaDesde (j : Nat) (hj : j<40) (t : Ficha) (h : t∈desde j) : t∈tabla := by
  apply (Literal.corresponde _).mpr
  exact Or.inr (Or.inr (List.mem_append_right _ <| List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,h⟩))
private theorem tablaFin : (⟨164,124,0,3⟩ : Ficha)∈tabla :=
  tablaDesde 39 (by decide) _ (by simp [desde])
private theorem tablaCab (b : Bool) : (⟨0,125,b.toNat,433+b.toNat⟩ : Ficha)∈tabla := by
  apply (Literal.corresponde _).mpr
  right; right
  cases b <;> exact List.mem_append_left _ (by simp)

private theorem une {a b c xs ys us vs} (h : Barrido a xs ys b) (g : Barrido b us vs c) :
    Barrido a (xs++us) (ys++vs) c := by
  induction h with
  | borde => simpa using g
  | paso hp _ ih => exact .paso hp (ih g)

private theorem copias (j : Nat) (hj : j<40) (bs : List Bool)
    (ok : j=0 ∨ ∀ b∈bs,b=false) :
    Barrido (125+j) (crudo bs) (normal bs) (125+j) := by
  induction bs with
  | nil => exact .borde _
  | cons b bs ih =>
    have ob : j=0 ∨ b=false := ok.imp_right (fun h => h b (by simp))
    have os : j=0 ∨ ∀ b∈bs,b=false := ok.imp_right (fun h x hx => h x (by simp [hx]))
    exact .paso (tablaDesde j hj _ (copiaDesde ⟨j,hj⟩ b ob)) (ih os)

private theorem copias0 (j m : Nat) (hj : j<40) :
    Barrido (125+j) (List.replicate m 0) (List.replicate m 3) (125+j) := by
  have h := copias j hj (List.replicate m false) (Or.inr (by intro b hb; simpa using (List.eq_of_mem_replicate hb)))
  simpa [crudo,normal] using h

private theorem cierra (m : Nat) : Barrido 164 (List.replicate (m+1) 0) (List.replicate (m+1) 3) 124 := by
  induction m with
  | zero => exact .paso tablaFin (.borde _)
  | succ m ih => exact .paso (tablaDesde 39 (by decide) _ (copiaDesde ⟨39,by decide⟩ false (Or.inr rfl))) ih

private theorem ultimos (r k m : Nat) (h : k+(r+1)=39) :
    Barrido (125+k) (rawZ (List.replicate (r+1) (m+1))) (colorZ (List.replicate (r+1) (m+1))) 124 := by
  induction r generalizing k with
  | zero =>
    have corte := tablaDesde k (by omega) _ (corteDesde ⟨k,by omega⟩)
    have eq : 125+(k+1)=164 := by omega
    rw [eq] at corte
    simpa [rawZ,colorZ,List.replicate_succ] using Barrido.paso corte (cierra m)
  | succ r ih =>
    have corte := tablaDesde k (by omega) _ (corteDesde ⟨k,by omega⟩)
    have inner := ih (k+1) (by omega)
    have todo := une (copias0 (k+1) (m+1) (by omega)) inner
    simpa only [List.replicate_succ (n:=r+1),rawZ,colorZ,List.flatMap_cons,List.replicate_succ (n:=m+1),
      List.cons_append] using Barrido.paso corte todo

theorem construye (b : Bool) (bs : List Bool) (m : Nat) :
    let ls := List.replicate 39 (m+1)
    Barrido 0 (crudo (b::bs)++rawZ ls) ((433+b.toNat)::(normal bs++colorZ ls)) 124 := by
  exact .paso (tablaCab b) (une (copias 0 (by decide) bs (Or.inl rfl)) (ultimos 38 0 m (by decide)))

#print axioms construye

private theorem validaOeste : tabla.all (fun f => decide (1<f.norte → f.oeste≤124))=true := by decide

theorem primera {w N : Nat} {raw : Nat → Nat} {t : Nat → Ficha} (r : Celdas.Raster w N raw t)
    (bits : ∀ i<w,raw i≤1) :
    w<N ∧ Barrido 0 ((List.range w).map raw) ((List.range w).map (fun i => (t i).sur)) 124 := by
  have hw := r.ancho
  have hN := r.alto
  have norte (i : Nat) (hi : i<w) : (t i).norte=raw i := by
    simpa [hi] using r.vertical i (by omega)
  have regla (i : Nat) (hi : i<w) := (of_decide_eq_true
    (List.all_eq_true.mp tablaCaso _ (r.legal i (by omega))) : caso (t i)) (by rw [norte _ hi]; exact bits i hi)
  have ult := regla (w-1) (by omega)
  have ben : (t (w-1)).este=124 ∨ 125≤(t (w-1)).este := by
    rcases ult with h|⟨_,_,r₁|r₂⟩ <;> omega
  have strict : w<N := by
    by_cases eq : w=N
    · have f := r.finH
      rw [←eq] at f
      omega
    · omega
  have first := regla 0 hw
  have west := r.horizontal 0 (by omega)
  simp at west
  have cabe : 1<(t 0).sur := by rcases first with h|h <;> omega
  have nv := r.vertical w strict
  simp at nv
  have high := (of_decide_eq_true (List.all_eq_true.mp validaOeste _ (r.legal w strict)) :
    1<(t w).norte → (t w).oeste≤124) (by omega)
  have nxt := r.horizontal w strict
  simp [Nat.ne_of_gt hw] at nxt
  have cierre : (t (w-1)).este=124 := by omega
  have agrega (i : Nat) (hi : i≤w) :
      Barrido 0 ((List.range i).map raw) ((List.range i).map (fun j => (t j).sur))
        (if i=0 then 0 else (t (i-1)).este) := by
    induction i with
    | zero => exact .borde _
    | succ i ih =>
      have hiw : i<w := by omega
      have hilo := r.horizontal i (by omega)
      have cel : Barrido (if i=0 then 0 else (t (i-1)).este) [raw i] [(t i).sur] (t i).este := by
        rw [←hilo,←norte i hiw]
        exact .paso (r.legal i (by omega)) (.borde _)
      simpa [List.range_succ,List.map_append] using une (ih (by omega)) cel
  exact ⟨strict,by simpa [Nat.ne_of_gt hw,cierre] using agrega w (Nat.le_refl w)⟩

#print axioms primera

open H2.FilaE H2.BitsE H2.Operacion H21.Fichas H11.Balance

def apagados (ls : List Nat) : List Bloque := ls.map (fun n => (false,List.replicate n false))

private theorem valorResto (ls : List Nat) : packLista 2 (rawZ ls)=0 := by
  have zs (n : Nat) (t : List Nat) : packLista 2 (List.replicate n 0++t)=2^n*packLista 2 t := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,packLista,ih,Nat.pow_succ]; ac_rfl
  induction ls with
  | nil => rfl
  | cons n ls ih => change packLista 2 (List.replicate (n+1) 0++rawZ ls)=0; rw [zs,ih,Nat.mul_zero]

private theorem valorPrimero (bs : List Bool) (ls : List Nat) :
    packLista 2 (crudo bs++rawZ ls)=numero bs := by
  induction bs with
  | nil => exact valorResto ls
  | cons b bs ih => change b.toNat+2*packLista 2 (crudo bs++rawZ ls)=2*numero bs+b.toNat; rw [ih,Nat.add_comm]

private theorem bandasApagadas (ls : List Nat) : (colorZ ls).map vAnt=bandas (apagados ls) := by
  induction ls with
  | nil => rfl
  | cons n ls ih =>
    change ((5::List.replicate n 3)++colorZ ls).map vAnt=
      marcado (false,List.replicate n false)++bandas (apagados ls)
    simp [List.map_append,ih,marcado,normales,vAnt]

private theorem valorCero (n : Nat) : numero (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,H2.BitsE.numero,ih]

theorem bancoInicial {ns ss : List Nat} (h : Barrido 0 ns ss 124) (bits : ∀ n∈ns,n≤1) :
    ∃ x : Bloque, ∃ otros : List Bloque, otros.length=39 ∧
      numero (x.1::x.2)=packLista 2 ns ∧ (∀ z∈otros,numero (z.1::z.2)=0) ∧
      ss.map vAnt=cabBits 213 (x.1::x.2)++bandas otros := by
  obtain ⟨b,bs,ls,ln,raw,col⟩ := inicializa h bits
  refine ⟨(b,bs),apagados ls,by simpa [apagados] using ln,?_,?_,?_⟩
  · rw [raw]; exact (valorPrimero (b::bs) ls).symm
  · intro z hz
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hz
    simp [H2.BitsE.numero,valorCero]
  · rw [col,List.map_cons,List.map_append,bandasApagadas]
    have nm : (normal bs).map vAnt=normales bs := by
      induction bs with
      | nil => rfl
      | cons a bs ih => cases a <;> simp [normal,normales,vAnt] at ih ⊢ <;> simpa [List.map_map,vAnt] using ih
    rw [nm]
    cases b <;> rfl

theorem rasterInicial {w N d : Nat} {raw : Nat → Nat} {t : Nat → Ficha} (r : Celdas.Raster w N raw t)
    (bits : ∀ i<w,raw i≤1) (entrada : pack 2 w raw=d) :
    w<N ∧ ∃ x : Bloque, ∃ otros : List Bloque, otros.length=39 ∧
      numero (x.1::x.2)=d ∧ (∀ z∈otros,numero (z.1::z.2)=0) ∧
      ((List.range w).map (fun i => (t i).sur)).map vAnt=cabBits 213 (x.1::x.2)++bandas otros := by
  obtain ⟨more,row⟩ := primera r bits
  have b : ∀ n∈(List.range w).map raw,n≤1 := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    exact bits i (List.mem_range.mp hi)
  have dto : packLista 2 ((List.range w).map raw)=d := by
    rw [packListaInd,List.length_map,List.length_range,←entrada]
    apply extPack
    intro i hi
    simp [hi]
  obtain ⟨x,otros,n,xv,ov,sv⟩ := bancoInicial row b
  exact ⟨more,x,otros,n,xv.trans dto,ov,sv⟩

#print axioms rasterInicial

private theorem largos (n m : Nat) : (rawZ (List.replicate n m)).length=n*(m+1) := by
  induction n with
  | zero => simp [rawZ]
  | succ n ih =>
    change (List.replicate (m+1) 0++rawZ (List.replicate n m)).length=(n+1)*(m+1)
    rw [List.length_append,List.length_replicate,ih,Nat.succ_mul,Nat.add_comm]

theorem uniforme (d m : Nat) (cabe : d<2^(m+2)) :
    ∃ ns ss : List Nat, ns.length=40*(m+2) ∧ packLista 2 ns=d ∧ (∀ x∈ns,x≤1) ∧
      Barrido 0 ns ss 124 ∧ ss.map vAnt=cabBits 213 (palabra (m+2) d)++
        bandas (apagados (List.replicate 39 (m+1))) := by
  let b := decide (d%2=1)
  let bs := palabra (m+1) (d/2)
  let ls := List.replicate 39 (m+1)
  let ns := crudo (b::bs)++rawZ ls
  let ss := (433+b.toNat)::(normal bs++colorZ ls)
  have dr : palabra (m+2) d=b::bs := rfl
  have len : (crudo (b::bs)).length=m+2 := by simp [crudo,bs]
  refine ⟨ns,ss,?_,?_,?_,construye b bs m,?_⟩
  · dsimp only [ns,ls]; rw [List.length_append,len,largos]; omega
  · rw [show packLista 2 ns=numero (b::bs) from valorPrimero _ _,←dr,valorPalabra _ _ cabe]
  · intro x hx
    rcases List.mem_append.mp hx with ha|hz
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
      cases a <;> decide
    · obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hz
      have eq : x=0 := List.eq_of_mem_replicate hn
      omega
  · dsimp only [ss]
    rw [dr,List.map_cons,List.map_append,bandasApagadas]
    have nm : (normal bs).map vAnt=normales bs := by
      suffices gen : ∀ l : List Bool, (normal l).map vAnt=normales l from gen bs
      intro l; induction l with
      | nil => rfl
      | cons a l ih => cases a <;> simp [normal,normales,vAnt] at ih ⊢ <;> simpa [List.map_map,vAnt] using ih
    rw [nm]; cases b <;> rfl

#print axioms uniforme
end H22.Pistas.Inicio
