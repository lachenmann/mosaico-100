# S2. Pell relations, coefficient extraction and binary scale

Revised version 0.4. This text develops P1–P5 of the previous edition without changing E12–E28, the constants or Lean sources. The analytic assertions here revise the written proof; they are not presented as a new compilation by the assistant.

## P0. Interface, domains and notation

Let $L,P,J$ be integers with

$$L\ge3,\qquad P>0,\qquad1<J\le L.$$

Set $n=L$, $m=L+2P$, $a=n-1$, $b=P$ and $\nu=m-1=a+2b$. Thus $a\ge2$, $b>0$ and $3\le n<m$. E12–E28 are the seventeen equalities of Appendix A of the [manuscript](../MOSAICO-100-MANUSCRIPT-en-v0.2.md), with their 29 positive coordinates $z_0,\ldots,z_{28}$. There they are called $s_0,\ldots,s_{28}$; here we use $z_i$ for comparison with Lean.

We prove:

- **Reading:** if the coordinates exist, $J$ is a power of two and $a\mathbin{\&}b=0$.
- **Construction:** if $b$ is even, $J$ is a power of two and $a\mathbin{\&}b=0$, the coordinates exist.

In the common domain $a\ge2$, necessity of even $b$, proved in P5, is added. The three conditions—parity, disjointness and scale—therefore characterize existence. Evenness of $b$ is not assumed to first obtain scale in the reading direction. The bound $a\ge2$ matches the hypothesis of `H23.Puerto.reflejado_completo`; the formal reading theorem even accepts $a>0$. Restricting both directions here to their common domain removes no outer instance: in MOSAICO, $L>J\ge R>\Theta>4$.

Letters in this supplement are local. $t=z_0$ is a Pell base, $Y=z_4$, $s=t+Y$, $B=2t$ and $\mu=4tY-1$. They are not the outer quotient $t$, site count $N$, color bound $M=461$ or wire named $B$ in Appendix A. The latter is explicitly identified in P3.

## P1. Positive Pell solutions and divisibility of indices

For $s\ge2$, define integer pairs by

$$(X_0(s),Y_0(s))=(1,0),$$

$$(X_{i+1}(s),Y_{i+1}(s))=(sX_i(s)+(s^2-1)Y_i(s),\ X_i(s)+sY_i(s)).$$

Pair multiplication

$$(x,y)(u,v)=(xu+(s^2-1)yv,\ xv+yu)$$

multiplies the norms $x^2-(s^2-1)y^2$. By induction, every defined pair has norm one. Both coordinates are positive for $i>0$, $X_i>Y_i$, and $Y_i$ strictly increases. Also $X_{i+1}\ge sX_i$, hence $X_i\ge s^i$, and $Y_1=1$, $Y_2=2s$.

### Classification by descent

Let $x^2-(s^2-1)y^2=1$ with $x,y>0$. Then

$$(s-1)y<x\le sy.$$

The second inequality follows from $x^2=(s^2-1)y^2+1\le s^2y^2$, since $y\ge1$; the first follows by comparing squares. Multiplication by $(s,-1)$ produces

$$(x',y')=(sx-(s^2-1)y,\ sy-x).$$

The first component is positive: $(sx)^2-((s^2-1)y)^2=s^2+(s^2-1)y^2>0$. The second satisfies $0\le y'<y$, and the norm remains one. Repetition reaches $y'=0$, where positivity forces $x'=1$. Reversing the steps shows that $(x,y)=(X_i,Y_i)$ for some $i>0$. Monotonicity of $Y_i$ gives uniqueness.

The norm implies $\gcd(X_i,Y_i)=1$. Composition formulas give coordinates at sums of indices; for a negative index take $(X_i,-Y_i)$.

### Strong divisibility

Fix $i>0$ and $y=Y_i(s)$. Expanding the $k$th power of pair $(X_i,y)$ gives

$$Y_{ki}(s)\equiv kX_i(s)^{k-1}y\pmod{y^2}.$$

In particular $y\mid Y_{ki}$. For $j=ki+r$, $0\le r<i$, composition gives

$$Y_j\equiv X_{ki}Y_r\pmod y.$$

Since $X_{ki}^2\equiv1\pmod y$, the first factor is a unit. Since $0\le Y_r<Y_i=y$, it follows that

$$Y_i(s)\mid Y_j(s)\iff i\mid j.$$

If $y^2\mid Y_j$, first $i\mid j$, and then the preceding congruence and coprimality force $y\mid j/i$. In particular $y\mid j$.

### Congruences in the base

By the recurrence, the coordinates are integer polynomials in the base. Evaluating them at one gives $X_i(1)=1$, $Y_i(1)=i$. Thus, if $s\equiv1\pmod d$, then

$$X_i(s)\equiv1\pmod d,\qquad Y_i(s)\equiv i\pmod d.$$

Also $Y_i(-s)=(-1)^{i-1}Y_i(s)$ for $i>0$. These identities explain the changes of base below.

## P2. Anchoring a bounded index

Let $s\ge2$, $1\le k\le s$ and $y\ge k$. Consider two positive norm-one points $(x,y),(u,v)$ in base $s$, divisibility $v=y^2h$ with $h>0$, and a positive norm-one point $(d,z)$ in base

$$\beta=(s-1)(u^2-1)-1,$$

with

$$z=y+u q=k+y r,\qquad q,r>0.$$

These conditions force $(x,y)=(X_k(s),Y_k(s))$ and can be satisfied for that pair.

### Reading the index

Let $i,j,\ell$ be the three points' indices. The base satisfies $\beta\ge2$: already in the minimal case $s=2,u\ge2$ we obtain $(s-1)(u^2-1)-1\ge2$. We have

$$\beta\equiv-s\pmod u,\qquad\beta\equiv-1\pmod y.$$

The second congruence uses $u^2-1=(s^2-1)v^2$ and $y\mid v$. P1 also gives $y\mid j$ from $y^2\mid Y_j(s)=v$.

Modulo $u=X_j(s)$, the point at index $2j$ is $(-1,0)$: its first coordinate is $2u^2-1$ and its second is $2uv$. Translations by $2j$ and index reflection reduce $\ell$ to a $d_0$ with $0\le d_0\le j$ and

$$\ell\equiv\pm d_0\pmod{2j},\qquad Y_\ell(s)\equiv\pm Y_{d_0}(s)\pmod u.$$

Since changing base from $s$ to $-s$ only changes a sign, $z\equiv y\pmod u$ implies $y\equiv\pm Y_{d_0}(s)\pmod u$.

If $y>1$, then $v\ge y^2\ge2y$, $Y_{d_0}\le v$ and

$$u>\sqrt3\,v>\frac32v\ge v+y.$$

The negative congruence is therefore impossible, and the positive one implies integer equality: $Y_{d_0}=y$. Uniqueness in P1 gives $d_0=i$. Reducing modulo $y$ in $z\equiv Y_\ell(-1)\equiv\pm\ell$ gives

$$k\equiv\pm i\pmod y,$$

since $y\mid j$.

Since $y>1$, the index satisfies $i\ge2$. Then $y=Y_i(s)\ge2s$ and $y\ge2i$. The second bound starts from $Y_2=2s\ge4$ and continues because $Y_{r+1}(s)=X_r(s)+sY_r(s)\ge2Y_r(s)$ for $r\ge1$ and $s\ge2$. Thus $1\le i,k\le y/2$. The positive congruence forces $i=k$; the negative one can occur only if $i+k=y$, which in that interval likewise forces $i=k=y/2$. If $y=1$, classification gives $i=1$, and $1\le k\le y$ gives $k=1$.

### Constructing the anchor

Now suppose $y=Y_k(s)$. Choose $j=ky$. The power congruence of P1, applied to the index-$k$ point raised to power $y$, makes $v=Y_j(s)$ divisible by $y^2$. Take $u=X_j(s)$ and define $\beta$ as before.

Choose

$$\ell=\begin{cases}4j+k,&k\text{ odd},\\4j-k,&k\text{ even}.\end{cases}$$

The point at index $4j$ is $(1,0)$ modulo $u$. Using reflection and $Y_\ell(-s)=(-1)^{\ell-1}Y_\ell(s)$ gives $Y_\ell(\beta)\equiv y\pmod u$. Since $y\mid j$, the congruence $\beta\equiv-1\pmod y$ also gives $Y_\ell(\beta)\equiv k\pmod y$.

We have $\ell>y,k$ and $Y_\ell(\beta)\ge\ell$. Therefore the quotients $q=(Y_\ell(\beta)-y)/u$ and $r=(Y_\ell(\beta)-k)/y$ are strictly positive integers. This verifies every anchor condition. Its discriminant is $\beta^2-1=\Lambda(\Lambda-2)$ with $\Lambda=(s-1)(u^2-1)$, the form used by E19.

## P3. Identifying the concrete system's points

E12–E13 give a point $(t,h)=(z_0,z_1)$ in base $m+1$, with $h=mJz_2$. Positivity gives $t\ge2$. The congruence $Y_i(m+1)\equiv i\pmod m$ shows that its index is a positive multiple of $m$. Consequently

$$t\ge(m+1)^m,\qquad t\equiv1\pmod m.$$

E14 presents point $(z_3,Y)$ in base $t$, with $Y=z_4=mz_5\ge m$. Let $s=t+Y$. In base $s$, E16–E22 contain anchor P2 with

$$(x,y)=(z_6,z_7),\quad(u,v)=(z_9,z_{10}),\quad(d,z)=(z_{12},z_{13}),\quad k=m.$$

E17 gives $y=Yz_8\ge m$. E18 identifies $u^2-1=(s^2-1)v^2$. Thus wire $B$ of Appendix A is exactly

$$(s-1)(s^2-1)v^2=(s-1)(u^2-1)=H,$$

as E19 requires; a discriminant is not replaced by a mere resemblance of formulas. The remaining equations are $v=y^2z_{14}$ and the two congruences with positive quotients. P2 applies and fixes $y=Y_m(s)$.

Write $Y=Y_i(t)$. The congruence $t\equiv1\pmod m$ and $m\mid Y$ imply $m\mid i$. On the other hand, $s\equiv t\pmod Y$ and $Y\mid Y_m(s)$ imply $Y\mid Y_m(t)$. Strong divisibility in P1 gives $i\mid m$. Hence

$$i=m,\qquad Y=Y_m(t).$$

For the short point, E23–E25 give a positive norm equation in base $s$ with second coordinate $V=z_{20}$, $V\equiv n\pmod m$ and $0<V<z_6=X_m(s)$. If its index is $r$, inequality $Y_{m+1}(s)=X_m(s)+sY_m(s)>X_m(s)$ forces $1\le r\le m$. Since $s\equiv1\pmod m$, we obtain $r\equiv n\pmod m$. The interval $1\le n<m$ makes $r=n$ the unique possibility. Thus

$$z_{19}=X_n(s),\qquad z_{20}=Y_n(s).$$

The first point's index in base $m+1$ is not identified with index $m$ of the point in base $t$. Only the second is fixed exactly; the first is chosen sufficiently large in the construction.

## P4. A remainder determines a power and the scale

Set $B=2t$. With $F_r=Y_{r+1}(t)$, the recurrence is

$$F_0=1,\quad F_1=B,\quad F_{r+2}=BF_{r+1}-F_r.$$

By induction and Pascal's identity,

$$F_r=\sum_{j=0}^{\lfloor r/2\rfloor}(-1)^j\binom{r-j}{j}B^{r-2j}.$$

The sum $A_r$ of absolute coefficient values satisfies $A_0=A_1=1$ and $A_{r+2}=A_{r+1}+A_r$, hence $A_r\le2^r$. Since $r=\nu=m-1$ and $t\ge(m+1)^m\ge2^m$,

$$B\ge4\cdot2^\nu.$$

Separating the leading term of $Y=F_\nu$ yields

$$|Y-B^\nu|\le A_\nu B^{\nu-2},\qquad Y\ge\frac34B^\nu.$$

Here $\nu\ge2$, and a case without a tail only improves the inequality. For

$$\mu=(s^2-1)-(t-Y)^2=4tY-1=2BY-1$$

we deduce $\mu>B^n$, since $\nu+1=m>n$.

The sequence

$$S_r=X_r(s)+(B-s)Y_r(s)$$

starts with $S_0=1$, $S_1=B$ and satisfies $S_{r+2}=2sS_{r+1}-S_r$. The identity

$$2sB-B^2-1=\mu$$

gives $S_r\equiv B^r\pmod\mu$ by induction. Also $S_2=\mu+B^2$, and $S_r$ is positive and increasing: from two consecutive positive increasing terms, the recurrence with $s\ge2$ preserves these properties. In particular $S_n>\mu$.

E26–E28 state

$$S_n=\mu z_{24}+T,\quad T=Jz_{23},$$

$$H=\mu-(4z_{26}-3)T=z_{27}>0,\qquad T-H=z_{28}>0.$$

Since $z_{26}\ge1$ and $T>0$, the first inequality gives $T<\mu$. Uniqueness of the remainder, together with $0<B^n<\mu$, forces

$$T=B^n.$$

Norm equation E12 and $J\mid h$ give $t^2\equiv1\pmod J$. Thus $\gcd(t,J)=1$. Divisibility $J\mid(2t)^n$ implies $J\mid2^n$, so $J$ is a power of two. This step does not use evenness of $b=P$.

## P5. The nearby integer and binomial parity

Since $\nu=a+2b$, separate the expansion of $Y$ into terms of degree at least $a$:

$$Q=\sum_{j=0}^{b}(-1)^j\binom{\nu-j}{j}B^{2(b-j)},\qquad\epsilon=\frac{Y}{B^a}-Q.$$

$Q$ is an integer. All its terms except the last are even, since $B$ is even. Consequently

$$Q\equiv\binom{a+b}{b}\pmod2.$$

The terms of $\epsilon$ have normalized degrees $-2,-4,\ldots$. By the coefficient bound,

$$|\epsilon|\le\frac{A_\nu}{B^2}\le\frac14.$$

In the polynomial ring over $\mathbb F_2$, successive squaring gives $(1+x)^{2^r}=1+x^{2^r}$. Factoring according to the bits of $a+b$ shows that the coefficient of $x^b$ is one exactly when the bits of $b$ are contained in those of $a+b$. This is equivalent to carry-free addition of $a,b$: if a carry occurred, at its first position both bits would be one and the sum bit would be zero. Thus

$$Q\text{ odd}\iff a\mathbin{\&}b=0.$$

### What the margins force

Let $o=2z_{26}-1$, a positive odd integer. Using $\mu=2BY-1$ and $T=B^{a+1}$,

$$H=T+2(BY-To)-1.$$

Inequalities $0<H<T$ imply

$$1-T<2(BY-To)<1.$$

The middle term is an integer; in particular it is nonpositive. Hence

$$-\frac12<\frac{Y}{B^a}-o\le0.$$

Since $Q$ is already within $1/4$ of $Y/B^a$, we have $|o-Q|<3/4$; since both are integers, $o=Q$. Thus $Q$ is odd and bit disjointness follows. This completes the reading direction.

### Exclusion of odd b

If $b$ is odd, index $b+1$ occurs in the tail, since $a\ge2$ implies $b+1\le\lfloor\nu/2\rfloor$. Its sign is positive and its binomial coefficient is at least one. That term is therefore at least $B^{-2}$. The absolute sum of later terms is at most $A_\nu B^{-4}<B^{-2}$, using the preceding scale bound. Hence $\epsilon>0$.

But the margins already proved $o=Q$ and $Y/B^a-o\le0$, that is, $\epsilon\le0$. The contradiction excludes every solution with odd $b$ in the domain of P0. This written deduction does not extend the existing Lean terminal theorems to a new parity statement.

### Constructing the margins when b is even

If $b$ is even, the first omitted term in the expansion of $Y/B^a$ has sign $(-1)^{b+1}=-1$. Its absolute value is at least $B^{-2}$. Later terms, if any, have combined magnitude at most $A_\nu B^{-4}<B^{-2}$. Thus $\epsilon\le0$; if no terms are omitted, $\epsilon=0$.

If also $a\mathbin{\&}b=0$, then $Q$ is odd. The lower bound on $Y$ and the error show that $Q>0$. Choose

$$z_{26}=\frac{Q+1}{2},\qquad H=T+2T\epsilon-1.$$

Then

$$\frac T2-1\le H\le T-1.$$

Since $T>2$, both $H$ and $T-H$ are strictly positive integers. They are exactly $z_{27},z_{28}$. Positivity of quotient $z_{24}$ follows from $S_n>\mu$, $T<\mu$ and the congruence; positivity of $z_{23}$ is checked in P6.

The parity hypothesis has a precise role. For example, take $a=2$, $b=1$, $B=64$. Although $a\mathbin{\&}b=0$ and $Q=B^2-3$ is odd, $\epsilon=B^{-2}>0$. With $T=B^3$, the proposed margins give $H=T+2B-1>T$. This calculation illustrates the tail's positive sign. It is not an instance of the complete system: it does not satisfy its scale bound. The general exclusion of every solution with odd $b$ in the domain of P0 was proved above and is not deduced from this example.

## P6. Constructing all coordinates and the outer application

Assume $b$ even, $a\mathbin{\&}b=0$ and $J=2^j$, $1<J\le n$. In base $m+1$, start with the point at index $m$. Its second coordinate is divisible by $m$. Double the index $j$ times; the doubling identity multiplies that coordinate by $2X_i$ each time, making it divisible by $mJ$. The first point $(t,h)$ satisfies E12–E13 with positive quotient.

Choose $Y=Y_m(t)$ and its first coordinate for E14. Since $t\equiv1\pmod m$, $m\mid Y$, yielding the positive quotient in E15. Set $s=t+Y$ and take the point at index $m$ in that base. Its second coordinate $y=Y_m(s)$ is divisible by $Y$, since $s\equiv t\pmod Y$ and $Y_m(t)=Y$. Anchor P2, with $k=m$, produces its points and the positive quotients of E18–E22, including $v/y^2$ and both congruences.

Take the short point at index $n$ in base $s$. Its second coordinate $V=Y_n(s)$ satisfies $V\equiv n\pmod m$, since $s\equiv1\pmod m$, and $V>n$ since $n\ge3$. Thus the E24 quotient is positive. Since $n<m$, $V\le Y_m(s)<X_m(s)$, and margin E25 is positive as well.

From $2^j=J\le n$ we have $j\le n$, hence $J\mid B^n$. Set $T=B^n$ and $z_{23}=T/J>0$. Results P4–P5 provide positive quotient $z_{24}$ and the three rounding coordinates. The four unused coordinates $z_{11},z_{15},z_{16},z_{25}$ may be set to one. This accounts for all 29 system coordinates.

In the outer application, equations $R\mid W\mid J$ and the reading $J=2^j$ make $R,W,J$ even. Equality $G_w(R-1)=W-1$ makes $G_w$ odd. The packed expressions show that $L$ is odd and $P$ is even. Since subtracting one from an odd integer clears only its low bit, absent from $P$,

$$(L-1)\mathbin{\&}P=0\iff L\mathbin{\&}P=0.$$

For the outer converse those powers of two are chosen from the outset and the three disjoint pairs are constructed; thus $P$ is already even when this supplement's construction is applied. No hypothesis is introduced that depends circularly on existence of its own witnesses.
