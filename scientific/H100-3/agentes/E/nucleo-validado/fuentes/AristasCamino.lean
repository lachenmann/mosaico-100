import Aristas
import REGSublistas

namespace H12.Aristas
open H100.Interprete (Estado Banco Paso Llega)
open H11.Trayectoria (Ejecucion sale llega)
open H11.REGSublistas (Elegida Mascaras Balances)

def Cadena (s : Nat → Estado) (n : Nat) := ∀ i, i<n → Paso (s i) (s (i+1))

theorem llegaDeCadena (s : Nat → Estado) (n : Nat) (hc : Cadena s n) :
    Llega (s 0) (s n) := by
  induction n with
  | zero => exact .id _
  | succ n ih => exact (ih (fun i h => hc i (by omega))).trans (hc n (by omega)).llega

theorem cadenaDeLlega {a b : Estado} (h : Llega a b) :
    ∃ n s, s 0 = a ∧ s n = b ∧ Cadena s n := by
  induction h with
  | id s => exact ⟨0,fun _ => s,rfl,rfl,fun i hi => by omega⟩
  | @mas a b c p h ih =>
    obtain ⟨n,s,h0,hn,hc⟩ := ih
    let cons : Nat → Estado := fun j => match j with | 0 => a | k+1 => s k
    refine ⟨n+1,cons,rfl,hn,?_⟩
    intro i hi
    cases i with
    | zero => simpa [cons,h0] using p
    | succ i => exact hc i (by omega)

def PC (f : Nat → Nat) (k i : Nat) := llega (fun t => arista (f t)) k i

theorem cadenaDeEjecucion {f : Nat → Nat} {n k l : Nat} {I : Banco} {x : Nat → Banco}
    (miembro : ∀ i, i<n → f i ∈ ids) (ej : Ejecucion (fun i => arista (f i)) n k l I x) :
    Llega ⟨k,I⟩ ⟨l,x n⟩ := by
  obtain ⟨enl,arr,trans⟩ := ej
  let s : Nat → Estado := fun i => ⟨PC f k i,x i⟩
  have hc : Cadena s n := by
    intro i hi
    have origen : (arista (f i)).origen=PC f k i := by
      simpa [PC,sale,show i≠n by omega] using enl i (by omega)
    have fila : arista (f i) ∈ porFila (PC f k i) := origen ▸ miembroTabla (miembro i hi)
    exact (pasaFila ..).mpr ⟨_,fila,origen,rfl,trans i hi⟩
  have fin : l=PC f k n := by simpa [PC,sale] using enl n (by omega)
  have a : s 0 = ⟨k,I⟩ := by simp [s,PC,llega,arr]
  have b : s n = ⟨l,x n⟩ := by simp [s,fin]
  exact a ▸ b ▸ llegaDeCadena s n hc

theorem ejecucionDeCadena (s : Nat → Estado) (n : Nat) (hk : (s 0).pc<213)
    (hc : Cadena s n) :
    ∃ f : Nat → Nat, (∀ i, i<n → f i∈ids) ∧
      Ejecucion (fun i => arista (f i)) n (s 0).pc (s n).pc (s 0).reg (fun i => (s i).reg) := by
  classical
  have ac (i : Nat) : i≤n → (s i).pc<213 := by
    induction i with
    | zero => exact fun _ => hk
    | succ i ih =>
      intro hi
      obtain ⟨e,he,_,hd,_⟩ := (pasoLiteral _ _ (ih (by omega))).mp (hc i (by omega))
      exact hd ▸ limiteDestino he
  have h (i : Nat) : ∃ j : Nat, i<n → j ∈ ids ∧ activa (arista j) (s i) (s (i+1)) := by
    by_cases hi : i<n
    · obtain ⟨j,m,p⟩ := (pasoLiteral _ _ (ac i (by omega))).mp (hc i hi)
      exact ⟨j,fun _ => ⟨m,p⟩⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  let f := fun i => Classical.choose (h i)
  have elegido (i : Nat) (hi : i<n) := Classical.choose_spec (h i) hi
  refine ⟨f,fun i hi => (elegido i hi).1,?_,rfl,fun i hi => (elegido i hi).2.2.2⟩
  intro i hi
  have entrada : llega (fun t => arista (f t)) (s 0).pc i = (s i).pc := by
    cases i with
    | zero => rfl
    | succ i => exact (elegido i (by omega)).2.2.1
  rw [entrada]
  by_cases hit : i=n
  · simp [sale,hit]
  · simpa only [sale,ite_eq_right hit] using (elegido i (by omega)).2.1

def Paquete (e p d n : Nat) (M X V u : Nat → Nat) : Prop :=
  let B := 2^(d+1)
  Mascaras (d+1) n ids M ∧
  (∀ r, inicial e p r<B) ∧ (∀ r, X r<B^(n+1)) ∧ (∀ r, V r<B^n) ∧
  (∀ r, X r=V r+B^n*u r) ∧
  (∀ r, X r &&& (2^d*H11.Bloques.geometrica B (n+1))=0) ∧
  Balances B n 0 211 ids M arista X V (inicial e p)

theorem trayectoriaDePaquete {e p d n : Nat} {M X V u : Nat → Nat}
    (h : Paquete e p d n M X V u) :
    ∃ b, Llega ⟨0,inicial e p⟩ ⟨211,b⟩ := by
  obtain ⟨m,ini,rango,pref,corte,alto,bal⟩ := h
  obtain ⟨f,elige,hab⟩ := H11.REGSublistas.caminoEntero d n 0 211 ids M arista 0 X V u
    (inicial e p) m ini rango pref corte alto
  have miembros (i : Nat) (hi : i<n) : f i ∈ ids := by
    have hh := elige i hi
    have hm : f i ∈ ids.filter (fun j => H11.REGDigitos.seleccion (2^(d+1)) M j i) := by
      rw [hh]; simp
    exact (List.mem_filter.mp hm).1
  exact ⟨_,cadenaDeEjecucion miembros (hab.mp bal)⟩

#print axioms ejecucionDeCadena
#print axioms trayectoriaDePaquete
end H12.Aristas
