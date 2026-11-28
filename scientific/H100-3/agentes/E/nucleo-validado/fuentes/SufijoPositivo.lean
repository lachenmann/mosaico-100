import Corte
import Enlace
import CircuitoSignos

namespace H12.SufijoPositivo
open H100.Circuito H100.Circuito.Sufijo H100.B4 H12.Corte
abbrev Pos := {z : Int // 0<z}
abbrev CertPell := {v : Aux // v.positivos}

def siguiente (n : Nat) : Pos := ⟨(n:Int)+1,by omega⟩
def respaldo : Pos := ⟨1,by decide⟩

structure Datos where
  G : Pos
  H : Pos
  V : Pos
  A : CertPell
  C : CertPell
  D : CertPell
  q : Nat
  r : Nat
  s : Nat
  u : Nat
  v : Nat
  Q : Pos

def tramo (v : CertPell) : List Pos := by
  have h := v.property
  rcases h with ⟨⟨pa,pw,py,pU,pV,pH,pG,pJ,ppos,pneg⟩,⟨pu,pv,pb,ps,pt,ph,pi,pj,pq,pr,pf⟩⟩
  exact [⟨v.val.a,pa⟩, ⟨v.val.y,py⟩, ⟨v.val.w,pw⟩, ⟨v.val.v,pv⟩, ⟨v.val.u,pu⟩, ⟨v.val.b,pb⟩, ⟨v.val.t,pt⟩, ⟨v.val.s,ps⟩, ⟨v.val.h,ph⟩, ⟨v.val.i,pi⟩, ⟨v.val.j,pj⟩, ⟨v.val.q,pq⟩, ⟨v.val.r,pr⟩, ⟨v.val.V,pV⟩, ⟨v.val.U,pU⟩, ⟨v.val.H,pH⟩, ⟨v.val.pos,ppos⟩, ⟨v.val.neg,pneg⟩, ⟨v.val.f,pf⟩, ⟨v.val.G,pG⟩, ⟨v.val.J,pJ⟩]

def hojas (d : Datos) : List Pos :=
  [d.G] ++ tramo d.A ++ [d.H,d.V] ++ tramo d.C ++ tramo d.D ++
  [siguiente d.q,siguiente d.r,siguiente d.s,siguiente d.u,siguiente d.v,d.Q]

def pegar (w : Fin 593 → Int) (d : Datos) (j : Fin 593) : Int :=
  if j.val < 521 then w j else ((hojas d)[j.val-521]?.getD respaldo).val

theorem positiva (w : Fin 593 → Int) (d : Datos) (pw : ∀ j : Fin 593, j.val<521 → 0<w j) :
    ∀ k, 0<pegar w d k := by
  intro k
  unfold pegar
  split
  · exact pw k (by assumption)
  · exact Subtype.property _

theorem fijas (w : Fin 593 → Int) (d : Datos) :
    ∀ j : Fin 593, j.val<521 → w j=pegar w d j := by
  intro j hj
  simp [pegar,hj]

noncomputable abbrev nueva (e p : Int) (w : Fin 593 → Int) (d : Datos) :=
  Asignacion e p (pegar w d)

theorem lectura (e p : Int) (w : Fin 593 → Int) (d : Datos) (i : Nat) (lo : 523 ≤ i) (hi : i<595) :
    W (nueva e p w d) i = ((hojas d)[i-523]?.getD respaldo).val := by
  rw [hoja _ _ _ _ (by omega) hi]
  simp only [pegar]
  rw [ite_eq_right (by simp; omega),show i-2-521=i-523 by omega]

theorem auxBLeido (e p : Int) (w : Fin 593 → Int) (d : Datos) :
    auxB (nueva e p w d) = d.A.val := by
  simp (disch := decide) only [auxB,lectura]
  rfl

theorem auxHLeido (e p : Int) (w : Fin 593 → Int) (d : Datos) :
    auxH (nueva e p w d) = d.C.val := by
  simp (disch := decide) only [auxH,lectura]
  rfl

theorem auxVLeido (e p : Int) (w : Fin 593 → Int) (d : Datos) :
    auxV (nueva e p w d) = d.D.val := by
  simp (disch := decide) only [auxV,lectura]
  rfl

def Compatible (L P N : Int) (d : Datos) : Prop :=
  aceptaEntera 2 d.G.val (L+P+1) d.A.val ∧
  aceptaEntera (d.G.val+1) ((d.G.val+1)*d.H.val) (L+P+1) d.C.val ∧
  aceptaEntera d.G.val (d.G.val*d.V.val) (L+1) d.D.val ∧
  d.V.val-(d.r:Int)=(siguiente d.u).val ∧
  d.G.val-(2*(d.s:Int)+1)=(siguiente d.v).val ∧
  d.H.val=d.V.val*(d.G.val*(d.q:Int)+(2*(d.s:Int)+1))+(d.r:Int) ∧
  d.G.val=N*d.Q.val

theorem fabrica (L P N Q : Nat) (hq : 0<Q)
    (disj : L &&& P=0) (divide : 2^(L+P+1)=N*Q) :
    ∃ d : Datos, Compatible L P N d := by
  let G := 2^(L+P+1)
  have hp := (H11.Enlace.bitsConPell L P G).mpr ⟨rfl,disj⟩
  obtain ⟨H,V,g0,h0,v0,⟨a,ha⟩,⟨c,hc⟩,⟨z,hz⟩,q,r,s,u,v,hr,ht,hh⟩ := hp
  have pa : a.positivos := ha.1
  have pc : c.positivos := hc.1
  have pz : z.positivos := hz.1
  let d : Datos := ⟨⟨G,by omega⟩,⟨H,by omega⟩,⟨V,by omega⟩,
    ⟨a,pa⟩,⟨c,pc⟩,⟨z,pz⟩,q,r,s,u,v,⟨Q,by omega⟩⟩
  refine ⟨d,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [d,acepta,Int.natCast_add,Int.cast_ofNat_Int] using ha
  · simpa only [d,acepta,Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] using hc
  · simpa only [d,acepta,Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] using hz
  · simpa only [d,siguiente,H100.EXP01.desplazar,Int.natCast_add,Int.cast_ofNat_Int,Int.add_sub_cancel] using hr
  · simpa only [d,siguiente,H100.EXP01.desplazar,Int.natCast_add,Int.cast_ofNat_Int,Int.add_sub_cancel] using ht
  · simpa only [d,H100.EXP01.desplazar] using hh
  · simpa only [d,G,Int.natCast_mul] using congrArg (fun n : Nat => (n:Int)) divide

theorem cumpleFilas (e p : Int) (w : Fin 593 → Int) (d : Datos)
    (h : Compatible (W (nueva e p w d) 3098) (W (nueva e p w d) 3274) (W (nueva e p w d) 3) d) :
    filasB (nueva e p w d) ∧ filasH (nueva e p w d) ∧ filasV (nueva e p w d) ∧ finales (nueva e p w d) := by
  let σ := nueva e p w d
  have h523 : W σ 523 = d.G.val := lectura e p w d 523 (by decide) (by decide)
  have h545 : W σ 545 = d.H.val := lectura e p w d 545 (by decide) (by decide)
  have h546 : W σ 546 = d.V.val := lectura e p w d 546 (by decide) (by decide)
  have h589 : W σ 589 = (siguiente d.q).val := lectura e p w d 589 (by decide) (by decide)
  have h590 : W σ 590 = (siguiente d.r).val := lectura e p w d 590 (by decide) (by decide)
  have h591 : W σ 591 = (siguiente d.s).val := lectura e p w d 591 (by decide) (by decide)
  have h592 : W σ 592 = (siguiente d.u).val := lectura e p w d 592 (by decide) (by decide)
  have h593 : W σ 593 = (siguiente d.v).val := lectura e p w d 593 (by decide) (by decide)
  have h594 : W σ 594 = d.Q.val := lectura e p w d 594 (by decide) (by decide)
  obtain ⟨hb,hc,hd,hr,ht,hh,hq⟩ := h
  refine ⟨((copiaB σ).mpr ?_).2,((copiaH σ).mpr ?_).2,((copiaV σ).mpr ?_).2,(digito σ).mpr ?_⟩
  · simpa only [σ,auxBLeido,show W (nueva e p w d) 523 = d.G.val from h523] using hb
  · change aceptaEntera _ _ _ (auxH (nueva e p w d))
    rw [auxHLeido,h523,h545]
    exact hc
  · change aceptaEntera _ _ _ (auxV (nueva e p w d))
    rw [auxVLeido,h523,h546]
    exact hd
  · simp only [h523,h545,h546,h589,h590,h591,h592,h593,h594,siguiente,Int.add_sub_cancel]
    exact ⟨hr,ht,hh,hq⟩

theorem todasFilas (σ : String → Int) (hp : Prefijo σ) (hb : filasB σ) (hh : filasH σ)
    (hv : filasV σ) (hf : finales σ) : satisface json salidasJSON σ := by
  intro i hi
  change fila σ i
  by_cases lo : i<378
  · exact hp i lo
  · clear hp
    rcases hb with ⟨h378,h379,h380,h381,h382,h383,h384,h385,h386,h387,h388,h389,h390,h391⟩
    rcases hh with ⟨h392,h393,h394,h395,h396,h397,h398,h399,h400,h401,h402,h403,h404,h405⟩
    rcases hv with ⟨h406,h407,h408,h409,h410,h411,h412,h413,h414,h415,h416,h417,h418,h419⟩
    rcases hf with ⟨h420,h421,h422,h423⟩
    rcases (show i=378 ∨ i=379 ∨ i=380 ∨ i=381 ∨ i=382 ∨ i=383 ∨ i=384 ∨ i=385 ∨ i=386 ∨ i=387 ∨ i=388 ∨ i=389 ∨ i=390 ∨ i=391 ∨ i=392 ∨ i=393 ∨ i=394 ∨ i=395 ∨ i=396 ∨ i=397 ∨ i=398 ∨ i=399 ∨ i=400 ∨ i=401 ∨ i=402 ∨ i=403 ∨ i=404 ∨ i=405 ∨ i=406 ∨ i=407 ∨ i=408 ∨ i=409 ∨ i=410 ∨ i=411 ∨ i=412 ∨ i=413 ∨ i=414 ∨ i=415 ∨ i=416 ∨ i=417 ∨ i=418 ∨ i=419 ∨ i=420 ∨ i=421 ∨ i=422 ∨ i=423 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

#print axioms fabrica
#print axioms cumpleFilas
end H12.SufijoPositivo
