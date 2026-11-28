import MontajeHojas
import AristasMascaras

namespace H12.Montaje
open H12.Hojas521 H12.Aristas H11.Bloques H12.Prefijo
open H11.REGSublistas (subsuma)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Corrida where
  e : Nat
  p : Nat
  d : Nat
  n : Nat
  M : Nat → Nat
  X : Nat → Nat
  V : Nat → Nat
  u : Nat → Nat
  ancho : 315+e+p<2^(d+1)
  pk : Paquete e p d n M X V u

abbrev B (c : Corrida) := 2^(c.d+1)
abbrev H (c : Corrida) := 2^c.d
abbrev T (c : Corrida) := (B c)^c.n
abbrev N (c : Corrida) := (B c)^(c.n+1)
abbrev R (c : Corrida) := geometrica (B c) (c.n+1)
abbrev S (c : Corrida) := geometrica (N c) 315

def positivo (n : Nat) (hn : 0<n) : Pos := ⟨n,by omega⟩
theorem posBase (c : Corrida) : 0<B c := Nat.two_pow_pos _
theorem posTotal (c : Corrida) : 0<N c := Nat.pow_pos (posBase c)
theorem posTiempo (c : Corrida) : 0<T c := Nat.pow_pos (posBase c)
theorem geomPos (a t : Nat) : 0<geometrica a (t+1) := by simp only [geometrica]; omega

def asigna (c : Corrida) : Datos :=
  ⟨positivo (H c) (Nat.two_pow_pos _),positivo (N c) (posTotal c),positivo (T c) (posTiempo c),
   positivo (R c) (geomPos ..),positivo (B c-(315+c.e+c.p)) (Nat.sub_pos_of_lt c.ancho),
   fun j => c.M j.val, fun r => ⟨c.X r.val,c.V r.val,c.u r.val,
     positivo (T c-c.V r.val) (Nat.sub_pos_of_lt (c.pk.2.2.2.1 r.val)),
     positivo (N c-c.X r.val) (Nat.sub_pos_of_lt (c.pk.2.2.1 r.val))⟩,
   positivo (S c) (geomPos (N c) 314)⟩

noncomputable abbrev eta (c : Corrida) := σ c.e c.p (asigna c)

theorem reglas (c : Corrida) :
    V (eta c) 2=(H c:Int) ∧ V (eta c) 3=(N c:Int) ∧ V (eta c) 4=(T c:Int) ∧
    V (eta c) 5=(R c:Int) ∧ V (eta c) 6=((B c-(315+c.e+c.p):Nat):Int) ∧
    V (eta c) 522=(S c:Int) := ⟨hoja2 ..,hoja3 ..,hoja4 ..,hoja5 ..,hoja6 ..,hoja522 ..⟩

theorem baseEq (c : Corrida) : b (eta c) = (B c:Int) := by
  rw [b,(reglas c).1]
  simp [B,H,Nat.pow_succ,Int.mul_comm]

theorem Hcampo (c : Corrida) (r : Nat) (hr : r<40) :
    x (eta c) r 0=(c.X r:Int) ∧ x (eta c) r 1=(c.V r:Int) ∧ x (eta c) r 2=(c.u r:Int) ∧
    V (eta c) (322+5*r+3)=((T c-c.V r:Nat):Int) ∧ V (eta c) (322+5*r+4)=((N c-c.X r:Nat):Int) :=
  ⟨x0 _ _ _ _ hr,x1 _ _ _ _ hr,x2 _ _ _ _ hr,reg _ _ _ ⟨r,hr⟩ 3,reg _ _ _ ⟨r,hr⟩ 4⟩

theorem Min (c : Corrida) (j : Nat) (hj : j<315) : m (eta c) j = (c.M j:Int) :=
  mascara c.e c.p (asigna c) j hj

theorem tot (c : Corrida) (f : Nat → Bool) :
    total (eta c) (ids.filter f) = (subsuma ids c.M f:Int) :=
  totalHojas _ _ _ c.M (fun _ => rfl) _ (fun j h => List.mem_range.mp (List.mem_filter.mp h).1)

theorem totIds (c : Corrida) : total (eta c) ids = ((ids.map c.M).sum:Int) :=
  totalHojas _ _ _ c.M (fun _ => rfl) _ (fun j h => List.mem_range.mp h)

theorem inicialEq (c : Corrida) (r : Nat) : entrada (eta c) r = (Aristas.inicial c.e c.p r:Int) := by
  rw [entrada,entrada0,entrada1]
  by_cases h : r=0 <;> by_cases h' : r=1 <;> simp [Aristas.inicial,h,h']

private theorem quita (a b : Int) (eq : a+1=b) : a=b-1 := by omega

theorem perfilConstruido (c : Corrida) : Perfil (eta c) := by
  obtain ⟨m,_,xr,vr,split,_,flujo,actual,_⟩ := c.pk
  obtain ⟨_,hn,ht,hr,ha,hs⟩ := reglas c
  have hb := posBase c
  have bp : 1<B c := m.base
  have bn := posTotal c
  have s0 := banda (B c) (c.n+1) hb
  have s1 := banda (N c) 315 bn
  have castB : (((B c-1:Nat):Int)) = (B c:Int)-1 := by omega
  have castN : (((N c-1:Nat):Int)) = (N c:Int)-1 := by omega
  constructor
  · rw [hn,baseEq,ht]; simp [N,T,Nat.pow_succ,Int.mul_comm]
  · rw [hr,baseEq,hn]
    have eq : (B c-1)*R c+1=N c := s0
    have z := congrArg (fun k : Nat => (k:Int)) eq
    simp only [Int.natCast_add,Int.natCast_mul,castB,Int.cast_ofNat_Int] at z
    rw [Int.mul_comm]; omega
  · rw [baseEq,entrada0,entrada1,ha]
    rw [Int.ofNat_sub (Nat.le_of_lt c.ancho)]
    simp only [Int.natCast_add,Int.cast_ofNat_Int]
  · rw [totIds,hr,ht,m.suma]
    have eq := congrArg (fun k : Nat => (k:Int)) (H11.REGDigitos.franja (B c) c.n)
    change (_:Int) = (geometrica (B c) (c.n+1):Int)-((B c)^c.n:Int)
    simpa only [Int.natCast_add,Int.natCast_pow,Int.add_sub_cancel] using
      congrArg (fun z : Int => z-((B c:Int)^c.n)) eq.symm
  · intro l hl
    rw [desde,hacia,tot,tot,baseEq,ht]
    have eq := congrArg (fun k : Nat => (k:Int)) (flujo l)
    by_cases a : l=211 <;> by_cases z : l=0 <;>
      simpa [H11.Trayectoria.bit,eq_comm (a:=211) (b:=l),eq_comm (a:=0) (b:=l),a,z, Bool.beq_eq_decide_eq,Int.add_comm,Int.mul_comm,T,B] using eq
  · intro r rr
    obtain ⟨hx,hv,hu,_,_⟩ := Hcampo c r rr
    rw [hx,hv,hu,ht]
    simpa only [Int.natCast_add,Int.natCast_mul] using congrArg (fun k : Nat => (k:Int)) (split r)
  · intro r rr
    obtain ⟨_,hv,_,hm,_⟩ := Hcampo c r rr
    rw [ht,hv,hm,Int.ofNat_sub (Nat.le_of_lt (vr r))]
  · intro r rr
    obtain ⟨hx,_,_,_,hm⟩ := Hcampo c r rr
    rw [hn,hx,hm,Int.ofNat_sub (Nat.le_of_lt (xr r))]
  · intro r rr
    obtain ⟨hx,hv,_,_,_⟩ := Hcampo c r rr
    rw [hx,hv,baseEq,decrementos,incrementos,tot,tot,inicialEq]
    simpa only [Int.natCast_add,Int.natCast_mul,Bool.beq_eq_decide_eq] using congrArg (fun k : Nat => (k:Int)) (actual r)
  · rw [hn,hs]
    have eq : (N c-1)*S c+1=(N c)^315 := s1
    have z := congrArg (fun k : Nat => (k:Int)) eq
    apply quita
    simpa only [Int.natCast_add,Int.natCast_mul,castN,Int.cast_ofNat_Int,Int.natCast_pow] using z

#print axioms perfilConstruido
end H12.Montaje
