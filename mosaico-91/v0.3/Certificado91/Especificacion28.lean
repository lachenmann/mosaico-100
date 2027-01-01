import Resultado27
/- SPDX-License-Identifier: GPL-3.0-only
   Etapa 28. Especificación explícita sobre naturales y dominio de las secciones. -/
namespace E28
open FJ10.Resultado FJ10.Cinta M92.AM H21.Enunciado E27.Resultado
open E27.Formal E27.Cambio E27.Terminal E26.Constantes E26.Salida E26.Literal
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

def ecuacion (x : Nat → Nat) (r : FilaA) : Prop :=
  if r.suma then x r.a + x r.b = x r.c else x r.a * x r.b = x r.c

theorem cadaUna (x : Nat → Nat) (l : List FilaA) :
    prueba x l ↔ ∀ r ∈ l, ecuacion x r := by
  induction l with
  | nil => simp [prueba]
  | cons r rs ih => simp [prueba, ecuacion, ih]

theorem porEntrada (e p : Nat) :
    mosaico.admite e p ↔
    ∃ y : Fin 104 → {z : Nat // 0 < z},
      ∀ r ∈ filas, ecuacion (valorN mosaico e p y) r := by
  exact (natural (E23.Puerto.clave E26.Realiza.realiza) e p).trans
    (exists_congr fun _ => cadaUna _ _)

theorem especificacion :
    filas.length = 91 ∧
    (filas.filter (fun r => r.suma)).length = 38 ∧
    (filas.filter (fun r => !r.suma)).length = 53 ∧
    (∀ k ∈ mosaico.constantes, 0 < k) ∧ mosaico.constantes.length = 9 ∧
    (∀ r ∈ filas, r.a < 115 ∧ r.b < 115 ∧ r.c < 115) ∧
    ∀ W : Nat → Prop,
      (∃ n, ∃ M : Maquina n, ∀ p : Nat, 0 < p →
        (W p ↔ ∃ t, p ∈ eventos M (instante M t))) →
      ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0 < p →
        (W p ↔ ∃ y : Fin 104 → {z : Nat // 0 < z},
           ∀ r ∈ filas, ecuacion (valorN mosaico e p y) r) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · exact fun k hk => of_decide_eq_true (List.all_eq_true.mp formato91.1 k hk)
  · intro r hr
    have h : r.a < mosaico.ancho ∧ r.b < mosaico.ancho ∧ r.c < mosaico.ancho :=
      of_decide_eq_true (List.all_eq_true.mp formato91.2 r hr)
    exact h
  · intro W hw
    obtain ⟨e,he,h⟩ := universal91 W hw
    exact ⟨e,he,fun p hp => (h p hp).trans (porEntrada e p)⟩
#print axioms especificacion


open E22.Armonia E22.Puerto E23.Puerto E26.Realiza Etapa15 H11.Fuente
variable {e p e' p' : Nat}

theorem transporta (he : 0<e') (hp : 0<p') (h : mosaico.admite e p)
    (eq : e*(p*p) = e'*(p'*p')) : mosaico.admite e' p' := by
  obtain ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,pre,z⟩ :=
    (traduce (clave E26.Realiza.realiza) e p).mpr h
  obtain ⟨h0,pa,pb,pm⟩ := E26.Literal.lee listaPos pre
  rw [eq] at h0
  exact (traduce (clave E26.Realiza.realiza) e' p').mp
    ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,E26.Literal.arma listaPos he hp h0 pa pb pm,z⟩

theorem datoPar (h : mosaico.admite e p) :
    0 < e*(p*p) ∧ e*(p*p)%2=0 := by
  obtain ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,pre,z⟩ :=
    (traduce (clave E26.Realiza.realiza) e p).mpr h
  obtain ⟨h0,_,pb,pm⟩ := E26.Literal.lee listaPos pre
  have hd : 0 < e*(p*p) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hy43,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,a2,a4,_⟩ := pre
    rwa [←a4,←a2] at hy43
  obtain ⟨_,pa,_,_⟩ := E26.Literal.lee listaPos pre
  have hb0 := E26.Salida.cotas listaPos.theta listaPos.pequena h0
  rw [pm] at z
  obtain ⟨hb,_,j,hj⟩ := (E27.Nucleo.exacta hb0.2.1 (by rw [pa];exact hb0.2.2.2.2.2.2)).mp z
  rw [pb] at hb
  have hy := (paridad listaPos.theta listaPos.pequena h0 hj).mpr hb
  have hr := hb0.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,jj,_,_,_,eq⟩ := h0
  obtain ⟨r,hh⟩ := E22.Puerto.dos (show R*(t*u)=2^j by rw [← Nat.mul_assoc,←w,←jj,hj])
  have hz := parPot hh (by omega)
  have hw : W%2=0 := by rw [w,Nat.mul_mod R,hz,Nat.zero_mul]
  have hs : (R-2)%2=0 := by omega
  have hv := congrArg (fun n : Nat => n%2) eq
  change (Y+e*(p*p))%2=(W*Q+(R-2)*C)%2 at hv
  rw [Nat.add_mod Y,Nat.add_mod (W*Q),Nat.mul_mod W,Nat.mul_mod (R-2),hw,hs,hy] at hv
  exact ⟨hd,by omega⟩
#print axioms datoPar
#print axioms transporta


theorem prefijoAdmitido (h : mosaico.admite e p) :
    ∃ R W J G X Y, Prefijo (clave E26.Realiza.realiza) R W J G X Y (e*(p*p)) := by
  obtain ⟨hd,parD⟩ := datoPar h
  have he := Nat.pos_of_mul_pos_right hd
  have hp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hd)
  apply (E26.Salida.lista listaPos.theta listaPos.pequena parD).mpr
  apply (E26.Puerto.grafo listaPos he hp parD E26.Puerto.binario).mpr
  obtain ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,pre,z⟩ :=
    (traduce (clave E26.Realiza.realiza) e p).mpr h
  have ki := (E23.Puerto.fiel E26.Realiza.logro.1).impar
  exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,pre,
    (E27.Cambio.cambio E27.Nucleo.exacta listaPos ki parD pre).mpr z⟩


open E18.Puente E18.Cinta
theorem imagenTotal (e p : Nat) :
    mosaico.admite e p ↔
    ∃ i r : Nat, 0<i ∧ 0<r ∧ Emite i r ∧ e*(p*p)=2*q i*(r*r) := by
  constructor
  · intro h
    have hd := (datoPar h).1
    obtain ⟨R,W,J,G,X,Y,pre⟩ := prefijoAdmitido h
    have f := E23.Puerto.fiel E26.Realiza.logro.1
    have aj := (E23.Puerto.ajuste_iff E26.Realiza.logro.1).mpr E26.Realiza.logro.2.1
    obtain ⟨r,_,g,al⟩ := E22.Puerto.elimina f aj pre
    obtain ⟨Z,bs,v⟩ := E22.Armonia.lectura f rfl g (aj r g).1 al
    obtain ⟨ht,hx,ha⟩ := E21.Borde.forma.mp v
    obtain ⟨ps,k,rfl,hc⟩ := techo_iff.mp ht
    obtain ⟨hb,hv⟩ := E18.Puente.cifras ps k
    have gt := Nat.lt_of_le_of_lt f.umbral g
    have eq := E21.Universal.ida (fs:=(E18.Cinta.palabra ps k).map entero) gt rfl
      (show (2^r)^(E18.Cinta.palabra ps k).length=(2^r)^((E18.Cinta.palabra ps k).map entero).length
        by simp) hd (by simp [E18.Cinta.palabra]) hb hx ha
    rw [hv] at eq
    obtain ⟨i,t,hi,ht',em,heq⟩ := (E21.Universal.cinta ps).mp ⟨k,hc⟩
    refine ⟨i,t,hi,ht',em,?_⟩
    rw [Nat.mul_assoc 2,←Nat.pow_two t,←heq]
    omega
  · rintro ⟨i,t,hi,ht,em,eq⟩
    have hd : 0<e*(p*p) := eq.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) (qpos i)) (Nat.mul_pos ht ht)
    have he := Nat.pos_of_mul_pos_right hd
    have hp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hd)
    exact transporta he hp ((reconoce hi ht).mp em) eq.symm

#print axioms prefijoAdmitido
#print axioms imagenTotal

end E28
