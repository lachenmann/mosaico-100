import B4DAG
import EXP01
import Calendario
import Bloques

namespace H11.Enlace

def Pot (x n z : Nat) := ∃ v : H100.B4.Aux, H100.B4.acepta (x : Int) (z : Int) n v

theorem potencia (x n z : Nat) (hx : 0<x) (hn : 0<n) (hz : 0<z) :
    Pot x n z ↔ z=x^n := by
  unfold Pot
  rw [H100.B4.dag_iff (x : Int) (z : Int) n (by omega) hn (by omega)]
  rw [←Int.natCast_pow,Int.ofNat_inj]

theorem bitsConPell (L P G : Nat) :
    H100.EXP01.Puertas Pot L P G ↔ G=2^(L+P+1) ∧ L &&& P=0 :=
  H100.EXP01.EXP01 Pot potencia L P G

theorem extraeDimensiones (L P G B N T R Q : Nat)
    (p : H100.EXP01.Puertas Pot L P G) (size : 4≤B) (ht : 0<T)
    (split : N=B*T) (rect : R*(B-1)=N-1) (enlace : G=N*Q) :
    (L &&& P=0) ∧ ∃ d h : Nat, 2≤d ∧ 0<h ∧ B=2^d ∧ N=B^h ∧ T=B^(h-1) := by
  obtain ⟨hg,hbits⟩ := (bitsConPell L P G).mp p
  exact ⟨hbits, H11.Calendario.calendarioReal B N T R Q _
    size ht split rect (hg.symm.trans enlace)⟩

theorem fabricaEnlace (d h L P : Nat) (disj : L &&& P=0)
    (alto : 2^d*H11.Bloques.geometrica (2^(d+1)) h ≤ P) :
    ∃ G Q : Nat, 0<Q ∧ H100.EXP01.Puertas Pot L P G ∧ G=(2^(d+1))^h*Q := by
  obtain ⟨Q,hQ⟩ := H11.Bloques.calendarioCompleto d h L P alto
  have hpos : 0<Q := by
    cases Q with
    | zero =>
      simp only [Nat.mul_zero] at hQ
      have := Nat.two_pow_pos (L+P+1)
      omega
    | succ q => omega
  exact ⟨_,Q,hpos,(bitsConPell ..).mpr ⟨rfl,disj⟩,hQ⟩

-- Las dos ecuaciones de calendario y la última divisibilidad del JSON se
-- evalúan en Int. No se interpreta una resta negativa como resta truncada.
theorem calendarioEntero (b n t r g q : Int) (L P : Nat)
    (size : 4≤b) (hn : 0<n) (ht : 0<t) (hr : 0<r) (hg : 0<g) (hq : 0<q)
    (hN : n=b*t) (hR : r*(b-1)=n-1) (hG : g=n*q)
    (bits : H100.EXP01.Puertas Pot L P g.toNat) :
    L &&& P=0 ∧ ∃ d h : Nat, 2≤d ∧ 0<h ∧ b=(2:Int)^d ∧ n=b^h ∧ t=b^(h-1) := by
  have cb : (b.toNat:Int)=b := Int.toNat_of_nonneg (by omega)
  have cn : (n.toNat:Int)=n := Int.toNat_of_nonneg (by omega)
  have ct : (t.toNat:Int)=t := Int.toNat_of_nonneg (by omega)
  have cr : (r.toNat:Int)=r := Int.toNat_of_nonneg (by omega)
  have cg : (g.toNat:Int)=g := Int.toNat_of_nonneg (by omega)
  have cq : (q.toNat:Int)=q := Int.toNat_of_nonneg (by omega)
  have sn : n.toNat=b.toNat*t.toNat := by
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_mul,cn,cb,ct] using hN
  have rn : r.toNat*(b.toNat-1)=n.toNat-1 := by
    apply Int.ofNat_inj.mp
    have wb : ((b.toNat-1:Nat):Int)=b-1 := by omega
    have wn : ((n.toNat-1:Nat):Int)=n-1 := by omega
    rw [Int.natCast_mul,wb,wn,cr,hR]
  have gn : g.toNat=n.toNat*q.toNat := by
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_mul,cn,cg,cq] using hG
  obtain ⟨hd,d,h,sz,time,pb,pn,pt⟩ := extraeDimensiones L P g.toNat b.toNat n.toNat
    t.toNat r.toNat q.toNat bits (by omega) (by omega) sn rn gn
  refine ⟨hd,d,h,sz,time,?_,?_,?_⟩
  · simpa only [Int.natCast_pow,cb,Int.cast_ofNat_Int] using congrArg (fun v : Nat => (v:Int)) pb
  · simpa only [Int.natCast_pow,cb,cn] using congrArg (fun v : Nat => (v:Int)) pn
  · simpa only [Int.natCast_pow,cb,ct] using congrArg (fun v : Nat => (v:Int)) pt

#print axioms bitsConPell
#print axioms extraeDimensiones
#print axioms fabricaEnlace
#print axioms calendarioEntero
end H11.Enlace
