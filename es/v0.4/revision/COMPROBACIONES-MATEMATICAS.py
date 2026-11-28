"""Ensayos exactos de los pasos ampliados. No prueban universalidad ni ejecutan Lean.
Ejecutar desde cualquier directorio. Sólo imprime JSON; no altera archivos.
"""
from fractions import Fraction
from math import comb
import json

def pell(s,k,mod=None):
    D=s*s-1
    def mul(a,b):
        x,y=a;u,v=b;r=(x*u+D*y*v,x*v+y*u)
        return tuple(z%mod for z in r) if mod else r
    v=(1,0);base=(s,1)
    while k:
        if k&1:v=mul(v,base)
        base=mul(base,base);k//=2
    return v

def verify():
    tested=even=0
    for a in range(2,13):
      for b in range(1,13):
        n=a+1;m=n+2*b;nu=m-1;B=2**(m+1);t=B//2
        _,Y=pell(t,m)
        expansion=sum((-1)**j*comb(nu-j,j)*B**(nu-2*j) for j in range(nu//2+1))
        assert Y==expansion
        A=sum(comb(nu-j,j) for j in range(nu//2+1));assert A<=2**nu
        Q=sum((-1)**j*comb(nu-j,j)*B**(2*(b-j)) for j in range(b+1))
        eps=Fraction(Y,B**a)-Q
        assert abs(eps)<=Fraction(A,B*B)<=Fraction(1,4)
        assert (Q%2==1)==((a&b)==0)
        s=t+Y;mu=2*B*Y-1;T=B**n;X,V=pell(s,n);Sn=X+(B-s)*V
        assert mu>T and Sn%mu==T and Sn>mu and (Sn-T)//mu>0
        H=mu-(2*Q-1)*T
        assert H==T+2*T*eps-1
        if Q%2==1 and 0<H<T:assert a&b==0
        if b%2==0:
            assert eps<=0
            assert (Q%2==1 and 0<H<T)==((a&b)==0)
            even+=1
        tested+=1
    # Control negativo: una paridad omitida rompe este argumento de margen.
    a,b,B=2,1,64;Y=B**4-3*B**2+1;Q=B**2-3;T=B**3;mu=2*B*Y-1;H=mu-(2*Q-1)*T
    assert a&b==0 and Q%2==1 and H==T+127 and H>T
    anchor=0
    for s in range(2,13):
      for k in range(1,min(s,3)+1):
        x,y=pell(s,k);j=k*y;u,v=pell(s,j);beta=(s-1)*(u*u-1)-1
        ell=4*j+k if k%2 else 4*j-k
        assert x*x-(s*s-1)*y*y==1 and v%(y*y)==0
        assert beta>=2 and ell>max(y,k)
        assert pell(beta,ell,u)[1]==y%u
        assert pell(beta,ell,y)[1]==k%y
        anchor+=1
    return {'pasos_P4_P5':tested,'construcciones_paridad_par':even,'anclas_congruencias':anchor,'control_negativo_b_impar':{'a':2,'b':1,'B':64,'T':T,'H':H,'H_menos_T':H-T},'alcance':'Ensayos finitos exactos; no son soluciones completas de MOSAICO ni una nueva prueba de kernel.'}
if __name__=='__main__':print(json.dumps(verify(),ensure_ascii=False,indent=2))
