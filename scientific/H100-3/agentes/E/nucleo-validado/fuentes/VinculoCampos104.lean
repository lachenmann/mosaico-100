import ConstFis104
import Coeficientes104
namespace H22.Pistas104.Constantes
open H22.Pistas H22.Pistas.Campos
set_option maxRecDepth 65536
set_option maxHeartbeats 0
attribute [local irreducible] Campos.C0 Campos.Ce Campos.Cs Campos.d2 Campos.Ko Campos.Kt

theorem coeficientes :
    [umbral,K,Constantes.C0,Constantes.Ce,Constantes.Cs,Constantes.d2,Constantes.Ko,Constantes.Kt]=
      [D^(6*q),H21.Producto.mascara D q (fun _=>true),Campos.C0,Campos.Ce,Campos.Cs,
        Campos.d2,Campos.Ko,Campos.Kt] := by
  have h : fisicas=[1,2,D^(6*q),H21.Producto.mascara D q (fun _=>true),
      Campos.C0,Campos.Ce,Campos.Cs,Campos.d2,Campos.Ko,Campos.Kt,4] :=
    H22.Pistas.Coeficientes.identidad
  unfold umbral K Constantes.C0 Constantes.Ce Constantes.Cs Constantes.d2 Constantes.Ko Constantes.Kt
  rw [h]
  rfl

#print axioms coeficientes
end H22.Pistas104.Constantes
