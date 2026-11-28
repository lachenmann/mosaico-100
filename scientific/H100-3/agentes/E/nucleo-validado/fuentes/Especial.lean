import Poda
import Rechazo

namespace H2.Especial
open H100.Circuito H12.Corte H2.Rechazo

noncomputable def sigma (s : String → Int) (x : String) := if fija (indice.buscar x) then 1 else s x
def testigos (w : Fin 593 → Int) (j : Fin 593) := if fija (2+j.val) then 1 else w j

theorem pos {w : Fin 593 → Int} (hw : ∀ j,0<w j) : ∀ j,0<testigos w j := by
  intro j; unfold testigos; split <;> first | decide | exact hw j

theorem transporte (e p : Int) (w : Fin 593 → Int) :
    sigma (Asignacion e p w)=Asignacion e p (testigos w) := by
  funext x
  let i := indice.buscar x
  change (if fija i then 1 else vector e p w i)=vector e p (testigos w) i
  by_cases h : 2≤i ∧ i<595
  · have eq : 2+(i-2)=i := by omega
    simp [vector,testigos,show i≠0 by omega,show i≠1 by omega,show i-2<593 by omega,eq]
  · have nf : fija i=false := by
      unfold fija
      simp [show ¬(7≤i ∧ i<322) by omega]
    simp only [nf,Bool.false_eq_true,ite_false]
    by_cases a : i=0 <;> by_cases b : i=1 <;> simp_all [vector]
    split <;> omega

theorem invariantes (e p : Int) (w : Fin 593 → Int) (hw : ∀ j,0<w j)
    (cs : satisface json salidasJSON (Asignacion e p w)) : testigos w=w := by
  funext j
  unfold testigos
  split
  · rename_i h
    simp only [fija,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq := testigoFijo e p w hw cs _ h.2
    have eq : (⟨5+(2+j.val-7),by omega⟩ : Fin 593)=j := Fin.ext (by dsimp; omega)
    rw [eq] at hq
    exact hq.symm
  · rfl

noncomputable def edita : Nodo → Nodo
  | .var x => if fija (indice.buscar x) then .cte 1 else .var x
  | n => n

noncomputable def cambio (g : Nat → Nodo) (i : Nat) := edita (g i)

private theorem sinNuevasReferencias (n : Nodo) (i : Nat) : (edita n).orden i=n.orden i := by
  cases n with
  | var x => by_cases h : fija (indice.buscar x)=true <;> simp [edita,h,Nodo.orden]
  | _ => rfl

theorem ordenCambio {g : Nat → Nodo} (hg : ∀ i,(g i).orden i=true) (i : Nat) :
    (cambio g i).orden i=true := by
  exact (sinNuevasReferencias (g i) i).trans (hg i)

private theorem lectura (n : Nodo) (s : String → Int) (v q : Nat → Int) (i : Nat)
    (ho : n.orden i=true) (eq : ∀ a<i, v a=q a) :
    (edita n).eval s v=n.eval (sigma s) q := by
  cases n with
  | var x => by_cases h : fija (indice.buscar x)=true <;> simp [edita,h,Nodo.eval,sigma]
  | cte => rfl
  | suma a b | resta a b | prod a b =>
    simp only [Nodo.orden,Bool.and_eq_true,decide_eq_true_eq] at ho
    simp only [edita,Nodo.eval,eq a ho.1,eq b ho.2]

theorem evalCambio {g : Nat → Nodo} (hg : ∀ i,(g i).orden i=true) (s : String → Int) (i : Nat) :
    valor (cambio g) s i = valor g (sigma s) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [valor_ec _ _ _ (ordenCambio hg i),valor_ec _ _ _ (hg i)]
    exact lectura (g i) s _ _ i (hg i) ih

def regla : Nat → Regla
  | 0 => .directa | 1 => .conmuta | 2 => .ceroIzq | 3 => .ceroDer | _ => .unoIzq

def autoriza2 (g : Nat → Nodo) (j : Nat) (n : Nodo) (r : Nat) :=
  if r=5 then match n with
    | .resta a b => decide (a=b ∧ g j=.cte 0)
    | _ => false
  else if r=6 then match n with
    | .prod a b => decide (g b=.cte 1 ∧ j=a)
    | _ => false
  else autoriza g j n (regla r)

theorem paso2 {g : Nat → Nodo} (hg : ∀ i,(g i).orden i=true) (s : String → Int)
    (j : Nat) (n : Nodo) (r : Nat) (h : autoriza2 g j n r=true) :
    valor g s j=n.eval s (valor g s) := by
  have v (i : Nat) := valor_ec g s i (hg i)
  by_cases a : r=5
  · cases n <;> simp [autoriza2,a] at h
    obtain ⟨eq,cte⟩ := h
    rw [v j,cte]; simp [Nodo.eval,eq]
  by_cases b : r=6
  · cases n <;> simp [autoriza2,a,b] at h
    rename_i u t
    obtain ⟨cte,eq⟩ := h
    subst j
    have uno : valor g s t=1 := by rw [v t,cte]; rfl
    simp [Nodo.eval,uno]
  · exact paso v j n (regla r) (by simpa [autoriza2,a,b] using h)

def verifica (s g : Nat → Nodo) (mp rs : Nat → Nat) (n i : Nat) :=
  (s i).orden i && decide (mp i<n) && autoriza2 g (mp i) ((s i).trans mp) (rs i)

theorem valorIgual {s g : Nat → Nodo} {mp rs : Nat → Nat} {n t : Nat}
    (hg : ∀ i,(g i).orden i=true) (hv : ∀ i<t, verifica s g mp rs n i=true)
    (σ : String → Int) (i : Nat) (hi : i<t) : valor s σ i=valor g σ (mp i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := hv i hi
    simp only [verifica,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [valor_ec _ _ _ h.1.1,paso2 hg σ _ _ _ h.2]
    have ord := h.1.1
    cases hh : s i <;> simp [Nodo.orden,hh] at ord <;> simp only [Nodo.eval,Nodo.trans]
    all_goals rw [ih _ ord.1 (by omega),ih _ ord.2 (by omega)]

#print axioms invariantes
#print axioms valorIgual
end H2.Especial
