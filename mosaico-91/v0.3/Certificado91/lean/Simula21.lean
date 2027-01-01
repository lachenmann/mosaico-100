import Tabla21
namespace E21.Tabla
open E19.Barrido E19.Contadores E19.Carga H100.Interprete

theorem simula {a b : Estado} (h : Paso a b) (ha : a.pc<213)
    {f : R → Nat} (hf : Rel a.reg f) :
    b.pc<213 ∧ ∃ g : R → Nat, Rel b.reg g ∧
      paso maquina (pc a.pc) ([],f) = (pc b.pc,[],g) := by
  have lim := cotas ha
  cases h with
  | @inc k r i j op =>
    change k<213 at ha
    change bien k (programa k)=true at lim
    rw [op] at lim
    simp only [bien,decide_eq_true_eq] at lim
    refine ⟨lim.2,_,sube hf lim.1,?_⟩
    unfold paso
    rw [codigo ha,op]
    rfl
  | @cero k r i z t op hz =>
    change k<213 at ha
    change bien k (programa k)=true at lim
    rw [op] at lim
    simp only [bien,decide_eq_true_eq] at lim
    refine ⟨lim.2.1,f,hf,?_⟩
    have h0 : f (idx i)=0 := (hf i lim.1).trans hz
    unfold paso
    rw [codigo ha,op]
    simp [traduce,evalua,h0]
  | @pos k r i z t v op hv =>
    change k<213 at ha
    change bien k (programa k)=true at lim
    rw [op] at lim
    simp only [bien,decide_eq_true_eq] at lim
    refine ⟨lim.2.2,_,baja hf lim.1 hv,?_⟩
    have h0 : f (idx i)=v+1 := (hf i lim.1).trans hv
    unfold paso
    rw [codigo ha,op]
    simp [traduce,evalua,h0]
  | @salta k r j op =>
    change k<213 at ha
    change bien k (programa k)=true at lim
    rw [op] at lim
    simp only [bien,decide_eq_true_eq] at lim
    refine ⟨lim,f,hf,?_⟩
    unfold paso
    rw [codigo ha,op]
    rfl

theorem avanza {a : Estado} (ha : a.pc<213)
    (h1 : a.pc≠211) (h2 : a.pc≠212) : ∃ b, Paso a b := by
  obtain ⟨k,r⟩ := a
  change k<213 at ha
  change k≠211 at h1
  change k≠212 at h2
  have h := cotas ha
  cases op : programa k with
  | none => simp [op,bien] at h
  | some i =>
    cases i with
    | inc i j => exact ⟨_,.inc op⟩
    | dec i z p =>
      cases e : r i with
      | zero => exact ⟨_,.cero op e⟩
      | succ v => exact ⟨_,.pos op e⟩
    | salta j => exact ⟨_,.salta op⟩
    | acepta => simp [op,bien,h1] at h
    | rechaza => simp [op,bien,h2] at h

theorem noAcepta {s w} (h : Para maquina.fin (paso maquina) s w) : s ≠ pc 212 := by
  induction h with
  | finito => decide
  | @siguiente s w _ ih =>
    rintro rfl
    apply ih
    obtain ⟨bs,f⟩ := w
    cases bs <;> rfl

theorem completo {a b : Estado} (h : Llega a b) (hb : b.pc=211)
    (ha : a.pc<213) {f : R → Nat} (hf : Rel a.reg f) :
    Para maquina.fin (paso maquina) (pc a.pc) ([],f) := by
  induction h generalizing f with
  | id =>
    rw [hb]
    exact .finito
  | mas h _ ih =>
    obtain ⟨hc,g,hg,hp⟩ := simula h ha hf
    apply Para.siguiente
    rw [hp]
    exact ih hb hc hg

theorem correctoAux {s w} (h : Para maquina.fin (paso maquina) s w)
    {a : Estado} (ha : a.pc<213) {f : R → Nat} (hf : Rel a.reg f)
    (hs : s=pc a.pc) (hw : w=([],f)) :
    ∃ r, Llega a ⟨211,r⟩ := by
  induction h generalizing a f with
  | finito =>
    have he := congrArg Fin.val hs
    change 211%213=a.pc%213 at he
    obtain ⟨k,r⟩ := a
    change k<213 at ha
    change 211%213=k%213 at he
    have : k=211 := by omega
    subst k
    exact ⟨r,.id _⟩
  | @siguiente s w hh ih =>
    subst s;subst w
    by_cases h1 : a.pc=211
    · obtain ⟨k,r⟩ := a
      change k=211 at h1
      subst k
      exact ⟨r,.id _⟩
    have h2 : a.pc≠212 := by
      intro he
      exact noAcepta (Para.siguiente hh) (congrArg pc he)
    obtain ⟨b,hab⟩ := avanza ha h1 h2
    obtain ⟨hb,g,hg,hp⟩ := simula hab ha hf
    rw [hp] at ih
    obtain ⟨r,hr⟩ := ih hb hg rfl rfl
    exact ⟨r,.mas hab hr⟩

theorem acepta (i p : Nat) :
    E20.Par.aceptaDos maquina i p ↔
    ∃ r, Llega ⟨0,H12.Maquina.banco (H12.Maquina.inicial i p)⟩ ⟨211,r⟩ := by
  constructor
  · intro h
    exact correctoAux h (a:=⟨0,H12.Maquina.banco (H12.Maquina.inicial i p)⟩)
      (show (0:Nat)<213 by decide) (inicio i p) rfl rfl
  · rintro ⟨r,h⟩
    exact completo h rfl (show (0:Nat)<213 by decide) (inicio i p)

#print axioms simula
#print axioms avanza
#print axioms noAcepta
#print axioms completo
#print axioms correctoAux
#print axioms acepta
end E21.Tabla
