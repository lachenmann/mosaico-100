import MontajePerfil
import PrefijoBandas
import Proyeccion

namespace H12.Montaje
open H12.Proyeccion H12.Corte H12.Hojas521 H12.Aristas H12.Prefijo
open H100.Circuito H100.Circuito.Sufijo H100.Interprete
open H11.Bloques H11.REGSublistas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem hojasPos (c : Corrida) : HojasPositivas (eta c) := by
  intro i lo hi
  rw [show V (eta c) i = (codifica (asigna c) ⟨i-2,by omega⟩).val from by
    have h := lee c.e c.p (asigna c) ⟨i-2,by omega⟩
    have eq : 2+(i-2)=i := by omega
    simpa only [eq] using h]
  exact Subtype.property _

theorem bitsConstruidos (c : Corrida) : Disj (puertoL.eval (eta c)) (puertoP.eval (eta c)) := by
  obtain ⟨hm,_,_,_,_,alt,_,_,cer⟩ := c.pk
  obtain ⟨hh,hn,ht,hr,_,_⟩ := reglas c
  let w := (c.d+1)*(c.n+1)
  have pot : 2^w=N c := Nat.pow_mul .. 
  apply (disjuncionFormulas (eta c) w (perfilConstruido c) (hojasPos c) (hn.trans (congrArg (fun n : Nat => (n:Int)) pot.symm))).mpr
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have mem : j ∈ ids := List.mem_range.mpr hj
    have hgeom := H11.REGDigitos.franja (B c) c.n
    have hk : geometrica (B c) c.n < N c := by
      have v := H11.REGDigitos.rangoPack (B c) c.n (fun _ => 1) (posBase c)
        (fun _ _ => hm.base)
      rw [H11.REGDigitos.unidades] at v
      exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (posBase c) (by omega))
    have hc := H11.Guardas.complemento w (c.M j) (geometrica (B c) c.n)
      (pot ▸ hm.rango j mem) (pot ▸ hk)
    obtain ⟨_,incl⟩ := hc
    have dis := incl (hm.inclusion j mem)
    rw [pot] at dis
    unfold Disj fprohib
    rw [Min c j hj,Int.toNat_natCast,hn,hr,ht]
    have z : (((N c:Int)-1)-((R c:Int)-(T c:Int))).toNat = N c-1-geometrica (B c) c.n := by
      have q := congrArg (fun t : Nat => (t:Int)) hgeom
      change (R c:Int) = _ at q
      rw [Int.natCast_add] at q
      change (R c:Int) = (geometrica (B c) c.n:Int)+(T c:Int) at q
      omega
    rw [z]; exact dis
  · intro r rr
    obtain ⟨hx,_,_,_,_⟩ := Hcampo c r rr
    unfold Disj
    rw [hx,hh,hr,←Int.natCast_mul,Int.toNat_natCast,Int.toNat_natCast]
    exact alt r
  · intro r rr
    obtain ⟨hx,_,_,_,_⟩ := Hcampo c r rr
    have bp := posBase c
    have eq : (B c:Int)-1=((B c-1:Nat):Int) := by omega
    unfold Disj
    rw [hx,baseEq,ceros,tot,eq,←Int.natCast_mul,Int.toNat_natCast,Int.toNat_natCast]
    exact cer r

def AritmeticaExp (s : String → Int) : Prop :=
  let L := puertoL.eval s
  let P := puertoP.eval s
  let n := V s 3
  0≤L ∧ 0≤P ∧ 0<n ∧ L.toNat &&& P.toNat=0 ∧
    ∃ Q : Nat, 0<Q ∧ 2^(L.toNat+P.toNat+1)=n.toNat*Q

theorem aritmeticaExp (c : Corrida) : AritmeticaExp (eta c) := by
  obtain ⟨hh,hn,_,hr,_,_⟩ := reglas c
  have bn := posTotal c
  obtain ⟨left,right,lb⟩ := tamanosFormulas (eta c) (perfilConstruido c) (hojasPos c)
  rw [hh,hr,←Int.natCast_mul] at lb
  have hoog : H c*R c ≤ (puertoP.eval (eta c)).toNat := by omega
  have dvd := calendarioCompleto c.d (c.n+1) (puertoL.eval (eta c)).toNat _ hoog
  obtain ⟨Q,hq⟩ := dvd
  have qpos : 0<Q := by
    cases Q with
    | zero =>
      rw [Nat.mul_zero] at hq
      have a := Nat.two_pow_pos ((puertoL.eval (eta c)).toNat+(puertoP.eval (eta c)).toNat+1)
      omega
    | succ q => exact Nat.succ_pos q
  refine ⟨?_,?_,by omega,bitsConstruidos c,Q,qpos,?_⟩
  · exact left
  · exact right
  · rw [hn,Int.toNat_natCast]
    exact hq

#print axioms aritmeticaExp
end H12.Montaje
