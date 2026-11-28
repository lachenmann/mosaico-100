import Hojas521
import Corte
import PrefijoBase

namespace H12.Montaje
open H100.Circuito H100.Circuito.Sufijo H12.Corte H12.Hojas521
open H12.Prefijo (V m x total entrada b)
open H12.Aristas (ids)

def ext521 (w : Fin 521 → Int) (j : Fin 593) : Int :=
  if h : j.val<521 then w ⟨j.val,h⟩ else 1

noncomputable abbrev σ (e p : Nat) (d : Datos) :=
  Asignacion (e:Int) (p:Int) (ext521 (fun j => (codifica d j).val))

theorem lee (e p : Nat) (d : Datos) (j : Fin 521) :
    V (σ e p d) (2+j.val) = (codifica d j).val := by
  change W _ _ = _
  rw [hoja _ _ _ _ (by omega) (by omega)]
  simp [ext521]

theorem entrada0 (e p : Nat) (d : Datos) : V (σ e p d) 0 = (e:Int) :=
  entrada_arbitraria _ 0 (by decide)
theorem entrada1 (e p : Nat) (d : Datos) : V (σ e p d) 1 = (p:Int) :=
  entrada_arbitraria _ 1 (by decide)
theorem hoja2 (e p : Nat) (d : Datos) : V (σ e p d) 2 = d.H.val := lee e p d 0
theorem hoja3 (e p : Nat) (d : Datos) : V (σ e p d) 3 = d.N.val := lee e p d 1
theorem hoja4 (e p : Nat) (d : Datos) : V (σ e p d) 4 = d.T.val := lee e p d 2
theorem hoja5 (e p : Nat) (d : Datos) : V (σ e p d) 5 = d.R.val := lee e p d 3
theorem hoja6 (e p : Nat) (d : Datos) : V (σ e p d) 6 = d.ancho.val := lee e p d 4
theorem hoja522 (e p : Nat) (d : Datos) : V (σ e p d) 522 = d.banda.val := lee e p d 520

theorem mascara (e p : Nat) (d : Datos) (i : Nat) (hi : i<315) :
    m (σ e p d) i = (d.M ⟨i,hi⟩ : Int) := by
  have h := lee e p d (im ⟨i,hi⟩)
  rw [posicionMascara] at h
  change V (σ e p d) (2+(5+i)) = (d.M ⟨i,hi⟩ : Int)+1 at h
  rw [show 2+(5+i)=7+i by omega] at h
  unfold m
  omega

theorem reg (e p : Nat) (d : Datos) (r : Fin 40) (k : Fin 5) :
    V (σ e p d) (322+5*r.val+k.val) = ((d.reg r).lee k.val).val := by
  have h := lee e p d (ir r k)
  rw [posicionRegistro] at h
  change V _ (2+(320+5*r.val+k.val)) = _ at h
  rwa [show 2+(320+5*r.val+k.val)=322+5*r.val+k.val by omega] at h
theorem x0 (e p : Nat) (d : Datos) (r : Nat) (hr : r<40) :
    x (σ e p d) r 0 = ((d.reg ⟨r,hr⟩).X:Int) := by
  have z : V (σ e p d) (322+5*r+0) = ((d.reg ⟨r,hr⟩).X:Int)+1 := reg e p d ⟨r,hr⟩ 0
  unfold x
  omega
theorem x1 (e p : Nat) (d : Datos) (r : Nat) (hr : r<40) :
    x (σ e p d) r 1 = ((d.reg ⟨r,hr⟩).V:Int) := by
  have z : V (σ e p d) (322+5*r+1) = ((d.reg ⟨r,hr⟩).V:Int)+1 := reg e p d ⟨r,hr⟩ 1
  unfold x
  omega
theorem x2 (e p : Nat) (d : Datos) (r : Nat) (hr : r<40) :
    x (σ e p d) r 2 = ((d.reg ⟨r,hr⟩).ultimo:Int) := by
  have z : V (σ e p d) (322+5*r+2) = ((d.reg ⟨r,hr⟩).ultimo:Int)+1 := reg e p d ⟨r,hr⟩ 2
  unfold x
  omega

theorem totalHojas (e p : Nat) (d : Datos) (M : Nat → Nat)
    (hm : ∀ j : Fin 315, d.M j=M j.val) (js : List Nat) (hj : ∀ i ∈ js, i<315) :
    total (σ e p d) js = ((js.map M).sum:Int) := by
  induction js with
  | nil => rfl
  | cons i is ih =>
    have hh := mascara e p d i (hj i (by simp))
    rw [hm] at hh
    have tail := ih (fun j h => hj j (List.mem_cons_of_mem _ h))
    simpa only [total,List.map_cons,List.sum_cons,Int.natCast_add,hh] using
      congrArg (fun z : Int => (M i:Int)+z) tail

#print axioms mascara
#print axioms reg
end H12.Montaje
