import Corto24
namespace E24.Puerta
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Control E24.Color E24.Corto
variable {A Q T : Type} {p : Banco A Q} {x y z k : Nat}

def horizontal (p : Banco A Q) := H.cero :: p.L.map (fun t => t.1)
def vertical (p : Banco A Q) := V.cero :: p.L.map (fun t => t.2.1)

theorem aparece (h : Datos p k) (hx : (codigo p).valida x) :
    (codigo p).o x ∈ horizontal p ∧ (codigo p).n x ∈ vertical p := by
  obtain ⟨t,g⟩ := hx
  change (lee p x).1 ∈ horizontal p ∧ (lee p x).2.1 ∈ vertical p
  rw [(lectura h.hd g).1]
  cases g with
  | cero => simp [horizontal,vertical,E23.Fiel.vacia]
  | sem b => simp [horizontal,vertical,semilla]
  | @ord i t _ he _ =>
    have hm : t∈p.L := List.mem_of_getElem? he
    exact ⟨List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨t,hm,rfl⟩)),
      List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨t,hm,rfl⟩))⟩

def empareja (p : Banco A Q) (k : Nat) (l : List T) (u v : Nat → T) (x y : Nat) :=
  ∀ i<19, bit p k (tag l i ∘ u) x = bit p k (tag l i ∘ v) y

theorem pares (h : Datos p k) (hx : (codigo p).valida x) (hy : (codigo p).valida y)
    {d : T} {u v : Nat → T} (hu : u 0=d) (hv : v 0=d)
    {l : List T} (hl : (d::l).length<2^19) (hm : u x∈d::l) :
    empareja p k (d::l) u v x y ↔ u x=v y := by
  have hh (i : Nat) : (tag (d::l) i ∘ u) 0=0 := by simp [hu,neutro]
  have gg (i : Nat) : (tag (d::l) i ∘ v) 0=0 := by simp [hv,neutro]
  rw [← paleta hl hm]
  constructor
  · intro he i hi
    have ht := he i hi
    rw [leeBit h (hh _) hx,leeBit h (gg _) hy] at ht
    exact ht
  · intro he i hi
    rw [leeBit h (hh _) hx,leeBit h (gg _) hy]
    exact he i hi

def pruebas42 (p : Banco A Q) (k x y z : Nat) :=
  guardas p k x ∧
  empareja p k (horizontal p) (codigo p).o (codigo p).e x y ∧
  empareja p k (vertical p) (codigo p).n (codigo p).s x z

theorem reconoce (h : Datos p k) (hx : parte (codigo p).K x)
    (hy : (codigo p).valida y) (hz : (codigo p).valida z) :
    pruebas42 p k x y z ↔ (codigo p).valida x ∧
     (codigo p).o x=(codigo p).e y ∧ (codigo p).n x=(codigo p).s z := by
  rw [pruebas42,reales h hx]
  by_cases g : (codigo p).valida x
  · have hl : p.L.length+1<2^19 := by
      have := h.hk
      have := h.hn
      have := h.hueco
      omega
    have ll : (horizontal p).length < 2^19 := by simpa [horizontal] using hl
    have vv : (vertical p).length < 2^19 := by simpa [vertical] using hl
    have hp := aparece h g
    have he := pares (u:=(codigo p).o) (v:=(codigo p).e) (d:=H.cero) h g hy rfl rfl ll hp.1
    have ve := pares (u:=(codigo p).n) (v:=(codigo p).s) (d:=V.cero) h g hz rfl rfl vv hp.2
    unfold horizontal vertical
    rw [he,ve]
  · simp [g]

open E23.Bordes E23.Puerto E22.Selector

def Empaque42 (r : Pesos) : Prop :=
  ∀ {u v t}, parte (clave r).K u → (clave r).valida v → (clave r).valida t →
    ((localiza (clave r) u v t &&& O r)=0 ↔ pruebas42 (banco r) 524286 u v t)

theorem centro42 {r : Pesos} (h : Rango r) (hn : r.n=524287) :
    Centro (clave r) (O r) ↔ Empaque42 r := by
  have hh := Enlace.datos h hn
  constructor
  · exact fun hc _ _ _ hu hv ht => (hc hu hv ht).trans (reconoce hh hu hv ht).symm
  · exact fun hc _ _ _ hu hv ht => (hc hu hv ht).trans (reconoce hh hu hv ht)

#print axioms aparece
#print axioms pares
#print axioms reconoce
#print axioms centro42
end E24.Puerta
