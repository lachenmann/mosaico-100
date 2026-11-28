import CircuitoSufijo
import EXP01

namespace H100.Circuito.Sufijo
open H100.Circuito

/- El propósito de las igualdades de puerto es hacer explícita cada coerción
   entre los hilos enteros del DAG y los naturales de la extracción binaria. -/
theorem bitsLeidos (σ : String → Int) (L P G H V : Nat)
    (cs : satisface json salidasJSON σ)
    (pos : ∀ i, 523 ≤ i → i < 595 → 0 < W σ i)
    (cL : W σ 3098 = (L : Int)) (cP : W σ 3274 = (P : Int))
    (cG : W σ 523 = (G : Int)) (cH : W σ 545 = (H : Int)) (cV : W σ 546 = (V : Int)) :
    G = 2^(L+P+1) ∧ L &&& P = 0 := by
  have nG := pos 523 (by decide) (by decide)
  have nH := pos 545 (by decide) (by decide)
  have nV := pos 546 (by decide) (by decide)
  obtain ⟨b,u,v⟩ := potenciasConcretas σ cs (fun i lo hi => pos i lo (by omega))
    (by omega) (by omega)
  have eN : ((L:Int)+(P:Int)+1).toNat = L+P+1 := by omega
  have eL : ((L:Int)+1).toNat = L+1 := by omega
  apply (H100.EXP01.EXP01_potencias L P G).mp
  refine ⟨H,V,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · apply Int.ofNat_inj.mp
    simpa only [cG,cL,cP,eN,Int.natCast_pow,Int.cast_ofNat_Int] using b
  · apply Int.ofNat_inj.mp
    simpa only [cG,cH,cL,cP,eN,Int.natCast_pow,Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] using u
  · apply Int.ofNat_inj.mp
    simpa only [cG,cV,cL,eL,Int.natCast_pow,Int.natCast_mul] using v
  · have hf (i : Nat) (hi : i < 424) : fila σ i := cs i hi
    obtain ⟨hr,ht,hh,_⟩ := (digito σ).mp
      ⟨hf 420 (by decide), hf 421 (by decide), hf 422 (by decide), hf 423 (by decide)⟩
    let libre (i : Nat) := (W σ i).toNat - 1
    have recup (i : Nat) (lo : 523 ≤ i) (hi : i < 595) :
        ((libre i + 1 : Nat) : Int) = W σ i := by
      have h := pos i lo hi
      dsimp [libre]
      omega
    refine ⟨libre 589, libre 590, libre 591, libre 592, libre 593, ?_, ?_, ?_⟩
    · simpa only [recup 590 (by decide) (by decide), recup 592 (by decide) (by decide), cV] using hr
    · simpa only [recup 591 (by decide) (by decide), recup 593 (by decide) (by decide), cG] using ht
    · simpa only [recup 589 (by decide) (by decide), recup 590 (by decide) (by decide),
        recup 591 (by decide) (by decide), cH,cV,cG] using hh

theorem bitsDelJSON (σ : String → Int) (cs : satisface json salidasJSON σ)
    (pos : ∀ i, 523 ≤ i → i < 595 → 0 < W σ i)
    (hL : 0 ≤ W σ 3098) (hP : 0 ≤ W σ 3274) :
    (W σ 523).toNat = 2^((W σ 3098).toNat + (W σ 3274).toNat + 1) ∧
    (W σ 3098).toNat &&& (W σ 3274).toNat = 0 := by
  have nG := pos 523 (by decide) (by decide)
  have nH := pos 545 (by decide) (by decide)
  have nV := pos 546 (by decide) (by decide)
  exact bitsLeidos σ _ _ _ (W σ 545).toNat (W σ 546).toNat cs pos
    (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms bitsLeidos
#print axioms bitsDelJSON
end H100.Circuito.Sufijo
