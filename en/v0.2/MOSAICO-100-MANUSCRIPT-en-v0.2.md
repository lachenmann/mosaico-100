# A universal Diophantine verifier using one hundred arithmetic operations via tilings

**A. Peña**  
Independent researcher

English working version 0.2 · 28 November 2026  
Translated from the frozen Spanish version 0.4, including mathematical supplements S1–S6. See the separate translation record for subsequent reproducibility evidence.

## Abstract

We present a fixed Diophantine system representing the output relation of a register machine with an explicit numbering. For any positive integers $e,p$, the program with code $e$ outputs $p$ if and only if an assignment of 45 positive integer witnesses satisfies 28 equalities. Evaluating their two sides, with reuse of computed results, uses 28 additions, 16 subtractions and 56 multiplications. We also construct an equivalent presentation with 145 positive integer witnesses and 128 equalities, whose verification uses exactly 44 additions and 56 multiplications, without subtractions or reuse of computed results between equations. The construction encodes executions through a fixed table of 1,289 tiles; an integer product checks selection and adjacency, and a system based on Pell equations imposes a power-of-two scale and binary support constraints. The equivalence with output, the link to the concrete artifacts and the arithmetic count have Lean certificates. A corollary extends this representation to provability in effectively presented finitary calculi; its general compiler retains a written mathematical justification outside the kernel. The bound concerns the stated model, with fixed integer constants of arbitrary size as zero-cost leaves. The same bound is not established when their construction is charged, nor is this contract identified with every detail of Jones's historical convention. Neither optimality nor historical priority of the techniques used is established.

**Keywords:** universal Diophantine representation; arithmetic complexity; register machines; tilings; Pell equations; formal certification.

## 1. Introduction

Jones announced a bound of one hundred arithmetic operations for checking solutions of a universal Diophantine system [2, p. 862]. Using the effective enumerability of the theorems of an axiomatizable theory, he interpreted this bound as the existence of arithmetic certificates for provable propositions. The subsequent paper [3] also treats this measure, alongside the number of unknowns and the degree.

Such a bound raises two distinct problems: constructing a universal representation and justifying the verifier's specific budget. Universality requires soundness and completeness for a fixed numbering; the count requires identifying the operations performed on a supplied assignment. An abstract Diophantine equivalence does not automatically preserve the number of operations of a concrete representation.

This work presents an explicit realization of that budget. It specifies the input machine, constants, system, operations and final comparisons. The formal certificate relates those same data to independently defined output semantics. The construction is not presented as a reconstruction of Jones's historical system, and does not use his bound as a premise in the proof of the output relation.

The proof proceeds as follows. A finite execution is transformed into a sequence of tiles with matching colors. The sequence is packed into an integer; three bands of a single product check selection and adjacency. The necessary binary constraints are grouped together and expressed through polynomial Pell relations. A remainder equality links the first row to the original parameters. Finally, normalization using intermediate variables eliminates subtractions without increasing the arithmetic cost.

The main result concerns systems and the unit arithmetic cost of checking an assignment. It yields neither a total decision procedure for provability, nor a bound on the time needed to search for certificates, nor a bound of one hundred bit operations. Nor do we claim that converting the system into a single polynomial preserves that budget.

## 2. Semantics and cost convention

### 2.1. Programs and output

An instruction has one of four types:

| Instruction | Effect |
|---|---|
| $\mathrm{HALT}$ | Halt without output. |
| $\mathrm{INC}(r,j)$ | Increment $R_r$ and jump to $j$. |
| $\mathrm{DEC}(r,u,v)$ | If $R_r=0$, jump to $u$; otherwise decrement $R_r$ and jump to $v$. |
| $\mathrm{OUT}(r,j)$ | Output $R_r$ if positive and jump to $j$; if zero, only jump. |

Registers contain natural numbers and are initially zero. The initial program counter is zero. A list of $n\ge1$ instructions is encoded by writing the unary field $1^n0$, followed by the fields of each instruction. The opcodes are $0,1,2,3$, and each natural-number field $a$ is written as $1^a0$. Every destination must be less than $n$, and trailing text is forbidden.

The complete word is mapped to an integer by prefixing its binary representation with a one. This convention preserves the empty word and leading zeros. Decoding is a total procedure returning either a valid list or failure.

We write $\operatorname{Emite}(e,p)$ when a reachable transition of the program decoded from $e$ outputs $p$. The predicate is false for an invalid code. In particular, visiting a register containing $p$ does not itself constitute an output.

### 2.2. Arithmetic verifiers

A verifier consists of leaves—parameters, witnesses and fixed integer constants—a directed acyclic graph of binary operations, and a list of pairs of wires whose values must be equal. Each gate computes an addition, an ordered difference or a product in $\mathbb Z$. A gate has unit cost, including when it computes a square or multiplication by a constant. A computed value may be reused.

Constants and lists are fixed before the inputs are chosen. Existential quantification restricts witnesses to $\mathbb N_{>0}$. Reading leaves, equality comparisons and the domain are declared separately from the arithmetic budget. Division, variable-exponent powers, bit access and searches are not available as verifier primitives.

The budget counts arithmetic operations of an explicit verifier; it does not express a minimum. The twelve constants may have any finite size; $\Theta$ has 170,149 bits. Their construction or reading is not charged, and the sizes of parameters and witnesses are unbounded. The original system uses one hundred gates with reuse; expanding each occurrence into trees gives 232 operations, and sharing only within each equality gives 191. The AM presentation uses one hundred operations without sharing computed results between equations.

We use $a\mathbin{\&}b$ for the intersection of the binary supports of two natural numbers. This symbol occurs in the proofs interpreting the equations; it does not denote a primitive circuit operation.

### 2.3. Notation and scopes

| Symbol | Scope and meaning |
|---|---|
| $e,p$ | Parameters: program code and output value. |
| $q=1289$, $M=461$, $D=2^{22}$ | Fixed table: tile count, color bound and field base. |
| $R,W,J$; $w,N$ | Outer radius and powers $W=R^w$, $J=R^N$. |
| $d=(e+p)^2+e$, $c$ | Initial datum and transport witness of §5.3. |
| $H_o$ | Outer mask $K_o(G+J)$. |
| $t,u$ in Appendix A | Outer quotients $Rt=W$, $Wu=J$. |
| $t=s_0$, $Y=s_4$, $B=2t$, $s=t+Y$ | Local notation for the Pell subsystem in §6 and S2. |
| $n=L$, $m=L+2P$, $a=L-1$, $b=P$ | Local parameters and indices in S2. |
| $H$ in S2 | Margin remainder: $\mu-(4z_{26}-3)T$; distinct from $H_o$. |
| $q$ as a quotient in a local lemma | Does not denote the number of tiles; the lemma's definition takes precedence. |

## 3. Main statements

**Theorem 1 — MOSAICO-100.** There is a fixed system $M(e,p,z)$ of 28 equalities, with 45 positive integer witnesses and twelve positive constants, such that

$$
\forall e,p>0,\qquad
\operatorname{Emite}(e,p)
\iff
\exists z\in\mathbb N_{>0}^{45}\ M(e,p,z).
$$

A single assignment $z$ simultaneously satisfies the 28 equalities. The concrete verifier of the system uses exactly 28 additions, 16 subtractions and 56 products, totaling one hundred operations.

**Theorem 2 — Positive AM presentation.** There is a fixed system $M_{\mathrm{AM}}(e,p,w)$ with 145 positive integer witnesses and 128 equalities such that

$$
\forall e,p>0,\qquad
\operatorname{Emite}(e,p)
\iff
\exists w\in\mathbb N_{>0}^{145}\ M_{\mathrm{AM}}(e,p,w).
$$

One hundred of its equalities have the form $a+b=c$ or $ab=c$, with each letter denoting a supplied leaf; the remaining 28 compare two leaves. The specified verifier uses exactly 44 additions and 56 products to check an assignment. Computed arithmetic results need not be shared between two equalities.

The stated coordinates are not claimed to be minimal: four of the original 45 are free and may be set to one. We retain the certified artifact's parametrization to preserve literal correspondence.

Appendices A–C give the 28 equalities, the twelve integer constants and the list of one hundred gates. Appendix D contains the one hundred AM relations and their comparisons. The simulation and Pell lemmas used in the proof are developed in the mathematical supplements linked below. S6 identifies the hypotheses of each connection, its formal declarations and the parts still outside the kernel.

## 4. From an output to a finite tiling

### 4.1. Interpreter and input word

A fixed ROM with 226 instructions and 40 registers recognizes the output relation. Its first 213 instructions receive $e,p$ and accept precisely when the public program outputs $p$. The memory of public registers with unbounded indices is represented by stacks: the empty stack has value zero, and prepending $v$ to a stack $s$ is encoded as $2^v(2s+1)$. Inversion removes factors of two and then the odd bit. These operations are implemented by increment and decrement loops, rather than verifier primitives.

The remaining thirteen instructions form a prologue recovering $e,p$ from

$$d=(e+p)^2+e.$$

Indeed, $\lfloor\sqrt d\rfloor=e+p$, since $0<e<2(e+p)+1$; the remainder after subtracting $(e+p)^2$ is $e$. A sweep through successive squares performs the recovery. Computing $d$ is charged to the DAG: one addition, one square and one addition.

The ROM proof checks the complete format, destinations and exact end of the code before simulating the selected instruction. A syntax error after the current program counter therefore cannot produce a spurious acceptance. The output routine compares the emitted value with $p>0$ and distinguishes output from a mere match in memory.

### 4.2. Tiles and boundaries

A tile is a quadruple $(o,e',n,s)$ of west, east, north and south colors. A row represents the 40 registers by nonempty groups of bits, with marks for register starts and a header containing the program counter. Horizontal states control copying, carry, borrow, zero testing and erasure. A pending borrow or carry cannot cross a register mark: this excludes decrementing zero and overflow within a group of fixed width.

The transition and initialization table has 1,287 tiles. We prepend

$$(0,0,0,460),\qquad(0,0,0,461),$$

and replace the north color $n$ of the old table by $460+n$ when $n\in\{0,1\}$. This gives $q=1289$ tiles with colors at most $M=461$. The two new tiles have indices zero and one and represent input bits.

A tiling is read as a list of $N$ sites of width $w$, with $0<w\le N$. Each west color matches the preceding east color, and each north color, from site $w$ onward, matches the south color $w$ sites earlier. The top boundary is zero. We also require east zero at $N-1$ and south zero at $N-w$. We do not assume that $w$ divides $N$.

**Lemma 3 — Finite simulation.** A tiling of this table whose seed prefix represents $d$ determines an accepting interpreter execution. Conversely, an output of $p$ by $e$ yields such a tiling with $N>w$ and a free high bit in the initial word.

**Proof.** Only the two seed tiles fit under a zero top boundary. After the initial row, consider the first reappearance of a seed, or the end if none reappears. The west and north sides of that seed—or the two final conditions—provide the boundaries of a prefix of the old table. In ordinary rows, matching colors force the transducer sweeps. The only erasure capable of producing the terminal boundary begins in the accepting state. Premature row closure or an incomplete last row cannot terminate before acceptance. This proves the reading direction even for tilings containing later seeds.

For the converse, an execution up to the output is finite. Choose groups wide enough for all values that occur, with a high zero bit in the input. Initialization and transition tiles, followed by a complete erasure row, construct the tiling. Prepending the seeds introduces the datum $d$. The invariants of each routine and the exhaustive tile rules appear in Supplement S1. $\square$

## 5. Arithmetic encoding of the tiling

### 5.1. Constants and selection

Fix

$$D=2^{22},\qquad q=1289,\qquad M=461,\qquad\Theta=D^{6q},$$

$$K=\sum_{j=0}^{q-1}D^j,\qquad h_k=(2k+1)q-1\quad(k=0,1,2).$$

Write $(o_j,e'_j,n_j,s_j)$ for tile $j$. Define

$$
\begin{aligned}
C_0&=\sum_{j<q}\left(D^{h_0-j}+(M-o_j)D^{h_1-j}+(M-n_j)D^{h_2-j}\right),\\
C_E&=\sum_{j<q}e'_jD^{h_1-j},\qquad
C_S=\sum_{j<q}s_jD^{h_2-j},\\
K_o&=(D-1)(D^{h_0}+D^{h_1}+D^{h_2}),\\
K_t&=D^{h_0}+M(D^{h_1}+D^{h_2}).
\end{aligned}
$$

These are fixed integers, independent of $e,p$ and the execution length. The largest constant, $\Theta$, requires 170,149 bits. Its size is stated even though loading constants is not charged in the unit-cost model.

For a radius $R$ and dimensions $W,J$, the witnesses $G_w,G$ satisfy

$$(R-1)G_w=W-1,\qquad(R-1)G=J-1.$$

We shall later derive $W=R^w$ and $J=R^N$. A selector is then represented as

$$X=\sum_{i<N}D^{j_i}R^i.$$

Once $R$ and $J$ have been established as powers of two, the equality $X+X_b=KG$, together with $X\mathbin{\&}X_b=0$, restricts the available positions to the powers $D^j$ at each site. At this point several positions could still be selected; the next product imposes uniqueness.

### 5.2. Three bands in one product

Consider

$$\mathcal Y=X(C_0+RC_E+WC_S),\qquad H_o=K_o(G+J).$$

Multiplication by $R$ shifts by one site and multiplication by $W=R^w$ shifts by one row. The centers of the three product bands check, respectively, the number of selected tiles, horizontal matching and vertical matching.

**Lemma 4 — Reading the product.** Assume that $R$ is a power of two, $R>\Theta$, $W=R^w$, $J=R^N$, $1\le w\le N$, the two geometric-series equalities hold, $A\ge0$, and the selector has the form $X=\sum_{i<N}(\sum_{j\in S_i}D^j)R^i$ with $S_i\subseteq\{0,\ldots,q-1\}$. The conditions

$$\mathcal Y=K_tG+A,\qquad A\mathbin{\&}H_o=0$$

impose exactly one tile at each site and the matches and boundaries of Lemma 3.

**Proof.** In each band, a selected index $l$ multiplied by table term $j$ falls at position $h_k+l-j$. Only $l=j$ contributes at the center $h_k$. The possible coefficients are bounded by $q$ or $2qM$, and

$$2qM=1188458<4194304=D.$$

The three bands do not overlap; their largest exponent is $6q-2$. The value at a site is less than $D^{6q-1}<R$, so there is no carry between sites either.

The mask $H_o$ observes the three centers at sites $0,\ldots,N$. For $i<N$, the first center must have value one, so a unique tile $j_i$ is selected. The other two require

$$M-o_{j_i}+e'_{j_{i-1}}=M,\qquad
M-n_{j_i}+s_{j_{i-w}}=M,$$

with zero preceding contribution at the initial boundaries. At $i=N$ there is no current selection; the centers must be zero and force $e'_{j_{N-1}}=0$ and $s_{j_{N-w}}=0$. The same equalities verify the converse for a valid sequence. $\square$

### 5.3. The input connection

This reading is applied after establishing the outer bounds in §7.1, in particular $2c<W$, and the power-of-two scale. E02 also gives $d<R$, and $R>\Theta$ implies $D\le R-1$. These bounds justify reading the initial digit and using uniqueness of the remainder. Here we explain the remainder mechanism; these bounds are not used as yet-unproved premises of the scale argument.

The outer equations include

$$I=d+(R-2)c,\qquad I+I_b=G_w,$$

$$X=WQ+G_w+(D-1)I.$$

Since the first indices are $f_i\in\{0,1\}$, the selector's remainder modulo $W$ is

$$G_w+(D-1)\sum_{i<w}f_iR^i.$$

Both candidate remainders belong to $[0,W-1]$: $I<G_w$ and $DG_w\le(R-1)G_w=W-1$. By uniqueness of the remainder,

$$I=\sum_{i<w}f_iR^i.$$

The disjointness $(2c)\mathbin{\&}G_w=0$ makes the base-$R$ digits of $2c$ even. Writing $c=\sum c_iR^i$, the identity $d+Rc=I+2c$ yields

$$d=f_0+2c_0,\qquad c_{i-1}=f_i+2c_i\ (1\le i<w),\qquad c_{w-1}=0.$$

Successive substitution gives $d=\sum_{i<w}f_i2^i$. This equality links the tiling to the two supplied parameters; the condition $I+I_b=G_w$ alone would not suffice.

## 6. Pell relations, scale and binary disjointness

The three disjointness conditions of the construction are grouped into

$$L=G_w+J(X+JA),\qquad P=2c+J(X_b+JH_o).$$

The last seventeen equalities of Appendix A form the Pell system, with parameters $n=L$, $m=L+2P$ and $J$. Supplement S2 gives its arithmetic proof by descent, congruences and coefficient estimates.

**Lemma 5 — Pell system.** Let $L,P,J$ be integers with $L\ge3$, $P>0$ and $1<J\le L$. Consider equalities E12–E28 with $n=L$ and $m=L+2P$, and their 29 strictly positive internal coordinates. Then:

These coordinates exist if and only if $J$ is a power of two, $(L-1)\mathbin{\&}P=0$ and $P$ is even.

The additional necessity of parity is proved in S2, P5: for odd $P$, the first omitted term is positive and dominates the tail, whereas the margins force a nonpositive error. This refinement belongs to the written proof; the cited Lean terminal theorems retain their reading direction without a parity hypothesis and their construction direction under parity.

The condition $L\ge3$ allows application of the formalized constructive direction with $a=L-1\ge2$. The outer system in fact satisfies $L>J\ge R>\Theta>4$. The parity of $P$ is not used before obtaining the scale in the reading direction. The complete proof and its correspondence with formal types appear in S2 and S6.

We describe the steps explaining both the system's role and its cost. In this section, $t=s_0$ is the local Pell base; it is not the outer quotient called $t$ in Appendix A. For $t\ge2$, let $X_i(t),Y_i(t)$ be the coordinates of

$$(t+\sqrt{t^2-1})^i.$$

Descent by multiplication with $(t,-1)$ classifies positive solutions of the norm equation. Congruences and divisibility properties of these sequences allow a long-index point $m$ and a short-index point $n$ to be fixed; the anchor performing this selection is developed in S2, P1–P3.

Set $B=2t$, $a=n-1$, $b=P$ and $\nu=m-1=a+2b$. The long-index point supplies $Y=Y_{\nu+1}(t)$, with expansion

$$Y=\sum_{j=0}^{\lfloor\nu/2\rfloor}(-1)^j\binom{\nu-j}{j}B^{\nu-2j}.$$

The guard parameters make $B$ large enough to isolate coefficients and remainders. In base $s=t+Y$, the combination

$$S_i=X_i(s)+(B-s)Y_i(s)$$

satisfies $S_n\equiv B^n\pmod{\mu}$, where

$$\mu=(s^2-1)-(t-Y)^2=2BY-1>B^n.$$

The final equalities impose $S_n=\mu q+T$, $T=Jz_{23}$ and two positive margins forcing $0<T<\mu$. Thus $T=B^n$. The first norm equation gives $t^2\equiv1\pmod J$; from $J\mid(2t)^n$ we deduce $J\mid2^n$. Hence $J$ is a power of two.

On the other hand, $Y/B^a$ is approximated by an integer whose parity agrees with that of $\binom{a+b}{b}$. In characteristic two, factoring $(1+x)^{a+b}$ according to its bits shows that this binomial coefficient is odd exactly when adding $a$ and $b$ involves no carry. The two margins force the approximating integer to be odd. In the constructive direction, the parity of $b$ controls the sign of the tail and allows the margins to be chosen strictly positive. This proves the required disjointness.

The logical sequence avoids a circular parity hypothesis. Before applying the lemma, we know $P>0$ and $L>J$ from the packed expressions, and $J\ge W\ge R>\Theta$ from E01–E04; all its bounds therefore hold. In constructing witnesses, $R,W,J$ are already chosen as powers of two and make $P$ even, so the additional hypothesis of the second direction also holds.

For odd $P$, the first omitted term of the tail is positive and dominates subsequent terms; the margins instead force a nonpositive error. Thus the system has no solution in the domain of Lemma 5. The example in S2 illustrates that sign without constituting an instance of the complete system.

The remaining sequence is as follows. First, $J$ is shown to be a power of two. Since $R\mid W\mid J$, so are $R,W$, and $G_w$ is odd. Then $L$ is odd and $P$ is even. Subtracting one from $L$ clears only a bit absent from $P$, so disjointness of $L-1$ and $P$ is equivalent to disjointness of $L$ and $P$.

The divisions, sequences and powers used in this proof interpret or construct witnesses. They are not added as primitives to the artifact's one hundred operations.

## 7. Proof of Theorem 1

### 7.1. Soundness

Suppose a positive assignment satisfies the 28 equalities. The first six give $R>\Theta$, $R>d$, $R\mid W\mid J$ and the two series. Lemma 5 makes $J$ a power of two. Write $R=2^r$, $W=2^u$, $J=2^v$. Divisibility $2^r-1\mid2^u-1$ implies $r\mid u$: dividing $u=kr+\ell$, $0\le\ell<r$, gives remainder $2^\ell-1$, which can only be zero. Similarly, $r\mid v$. Hence there are $w,N$ with $W=R^w$, $J=R^N$ and $1\le w\le N$; the series are $G_w=\sum_{i<w}R^i$ and $G=\sum_{i<N}R^i$.

The two lower blocks of each packed integer fit below $J$:

$$0<2c\le(R-2)c<I<G_w<W\le J,$$

$$0<X,X_b\le KG\le J-1.$$

Since $J$ is a power of two, global disjointness separates into

$$G_w\mathbin{\&}(2c)=0,\qquad X\mathbin{\&}X_b=0,\qquad A\mathbin{\&}H_o=0.$$

The reason is positional: if $J=2^j$, the bit intervals $[0,j)$ and $[j,2j)$ contain the two lower blocks without overlap; the block starting at $2j$ may have arbitrary length. The strict bounds prevent carries between them, and uniqueness of binary expansion gives equivalence with the three disjointness conditions. No length bound is needed for the upper block. Lemma 4 recovers the tiles; the connection in §5.3 recovers their initial word $d$. Lemma 3 and inversion of the prologue yield a transition of program $e$ outputting $p$.

### 7.2. Completeness

Suppose an output occurs. Lemma 3 gives a tiling with $N>w$ and initial datum $d<2^{w-1}$. Choose a power of two

$$R>\max(d,\Theta,K_t,4),\qquad W=R^w,\qquad J=R^N,$$

and the corresponding series. Let $I$ be the sparse integer of its bits and $X$ the tile selector. With $c_i=\lfloor d/2^{i+1}\rfloor$ and $c=\sum c_iR^i$, the transport equations and their disjointness condition hold.

The free high bit gives $0<I<G_w$; hence $I_b=G_w-I>0$. Since one of $q>1$ positions is chosen at each site, $X_b=KG-X>0$. The product conditions give $A=\mathcal Y-K_tG$ with support disjoint from $H_o$. Moreover, $X\ge R^{N-1}$ and $WC_S\ge R$, so $\mathcal Y\ge J>K_tG$ and $A>0$. The selector tail after the first row has quotient $Q>0$, since $N>w$.

The radius margins and dimension quotients are positive by construction. The three disjoint pairs produce $L,P$ with even $P$; the constructive direction of Lemma 5 supplies the remaining witnesses. The four free coordinates may be one. This yields a single positive assignment for the entire system. The tables and constants have not depended on the chosen output. This proves completeness and uniformity. $\square$

## 8. Positive normalization and proof of Theorem 2

Let $v_i$ be the value of wire $i$ in the original circuit: parameters at 0–1, witnesses at 2–46, constants at 47–58 and gates at 59–158. Introduce a positive variable for each gate output. Define the magnitudes

$$w_i=\begin{cases}-v_i,&i\in\{146,149\},\\v_i,&\text{otherwise}.\end{cases}$$

At leaf indices the original value is retained.

**Lemma 6 — Signs.** In every positive solution of the original system, $v_{146},v_{149}<0$ and all other gate outputs are positive.

**Proof.** The system's equalities identify subtraction margins with positive witnesses. The non-immediate cases are concentrated in the Pell system. Its first norm equation forces $s_0\ge2$, while $s_4=ms_5\ge2$. The positive classification of the norm equation with base $s_0$ excludes index one, whose second coordinate is one, and gives $s_4\ge2s_0$. Thus $v_{146}=s_0-s_4<0$ and $v_{149}=(s_0-s_4)s_{20}<0$.

Square 147 is positive. For 148 we obtain

$$(s_0+s_4)^2-1-(s_0-s_4)^2=4s_0s_4-1>0.$$

Equality E26 identifies wire 150 with $F s_{24}+Js_{23}>0$. Checking the remaining signs uses sums and products of positive values or margins: $R-1,R-2>0$, $S^2-1\ge3$, $B-2\ge1$, $4s_{26}-3\ge1$ and E25, E27, E28. The complete gate table verifies that all cases have been covered. $\square$

An ordinary subtraction is normalized as $v_b+v_i=v_a$. At wire 146 the relation is oriented as $w_{17}+w_{146}=w_{21}$. Square 147 is retained. The relations for wires 149 and 150 are

$$w_{146}w_{37}=w_{149},\qquad w_{149}+w_{150}=w_{36}.$$

The other relations follow the sign substitution. Each has exactly one addition or product, and the 28 final pairs remain unchanged. The count is $28+16=44$ additions and 56 products.

Given an original solution, Lemma 6 extends its 45 coordinates with the one hundred positive magnitudes. Given an AM solution, reverse the sign substitution; the one hundred relations reconstruct the original gates. Topological induction identifies those values with the unique DAG evaluation, and the 28 comparisons provide an original solution. Composing with Theorem 1 proves Theorem 2. $\square$

The orientation of a relation does not require solving it as an instruction of the original machine. In AM, all its operands and its proposed result are supplied leaves. The verifier computes one side from two operands and compares it with the third leaf. Even the relation involving wires 149 and 150 therefore needs only one addition.

In the AM-v1 materialization, leaf identifiers are permuted by

$$
\rho(i)=\begin{cases}
i,&0\le i<47,\\
i+100,&47\le i<59,\\
i-12,&59\le i<159.
\end{cases}
$$

For relation number $j$, with $0\le j<100$, a new gate $159+j$ computes the operation on leaves $\rho(a)$ and $\rho(b)$ and is compared with $\rho(c)$. The 28 renumbered pairs are then added. This specification fixes a DAG with 159 leaves and one hundred gates, without forward operands or equation-solving steps.

## 9. Corollary for effective provability

**Corollary 7.** For every effective presentation of a finitary calculus $T$, there is a positive code $e_T$, computable from that presentation and independent of $P$, such that

$$T\vdash P\iff\exists w\in\mathbb N_{>0}^{145}\ M_{\mathrm{AM}}(e_T,\ulcorner P\urcorner,w).$$

The codes $\ulcorner P\urcorner$ are positive. If the original presentation uses codes $k\in\mathbb N$, they are transported by $k\mapsto k+1$ and recovered using its inverse on positive integers; Theorem 2 is not applied with output zero.

Given the presentation, an accepted assignment allows a derivation of $P$ to be recovered effectively.

**Proof.** Enumerate the published axioms and rule instances in stages. At stage $s$, reconsider earlier instances and the available finite derivations. Every rule has finitely many premises; the maximum of the stages at which their justifications appear ensures that every finite derivation is eventually incorporated. Induction on certified lines gives soundness, and induction on the derivation tree gives completeness.

At each stage a concrete derivation is retained with every conclusion, and all instances published so far are reconsidered, not only new ones. A late premise does not cause an earlier published rule to be lost. Derivation/conclusion pairs are output. An effective simulation algorithm using tapes, stacks and register macros produces a v1 program; a projection retains only the public conclusion channel. Its code is $e_T$, computed before receiving the proposition. $P$ is transported through its binary text without testing provability. Applying Theorem 2 gives the equivalence.

If an assignment is accepted, soundness guarantees a public output of $\ulcorner P\urcorner$. Reenumerating the presentation's derivations until that event terminates and returns a proof. This recovery may ignore witness values after checking them. Its time and output are not bounded by the verifier's one hundred operations. $\square$

AM verification uses one hundred arithmetic operations and 128 equality comparisons. The domain contains 145 positive witnesses and two positive parameters: 147 domain conditions, declared separately and not counted as gates. The original system has 28 comparisons and 47 domain conditions. Generating the enumerator, searching for witnesses and recovering a derivation do not belong to those one hundred operations.

Effectivity is a hypothesis on the presentation: quantifying in Lean over abstract functions publishing lists does not prove those functions computable. The mathematical proof of the general compiler and its invariants is retained in the dossier; its complete mechanization is not part of the current terminal certificate. Supplement S3 details the written argument and its formalized endpoints.

## 10. Formal certification and reproduction

The relation `H11.Fuente.Emite` is defined through the decoder and operational semantics, without reference to MOSAICO. The terminal theorem `H23.Terminal.certificado` combines the equivalence with output, the DAG order and its cost. Literal JSON import checks dimensions, operators and references; the same graph is used for evaluation and counting.

The original historical stage records Lean 4.35.0. The consolidated clean rebuild of the original core and AM uses Lean 4.36.0. Terminal theorems of the sealed H100-3 scientific distribution include:

| Declaration | Scope |
|---|---|
| `H100AM.equivalencia_existencial` | Positive existential equivalence original↔AM. |
| `H100AM.misma_emision` | Equivalence of AM with public output. |
| `H100AM.emision_literal` | Connection with the AM JSON relations. |
| `H100AM.certificadoAM` | Output, 44 additions, 56 products and 128 equalities. |
| `H100AM.indice_exacto` | Exact index of the second Pell point. |
| `H100AMV1E.equivalencia` | AM system↔materialization of its verifier. |

Separately, the external supplement `ComposicionV1Claude.lean`, contributed and compiled by Claude (Anthropic) during review, proves `RevisorClaude.certificado_v1`: output equivalent to positive existential satisfaction for AM-v1, JSON constants and operation count. Its source and namespace are retained literally, with explicit credit. This module does not belong to the scientific H100-3 seal and is not presented as an original project terminal theorem. Its availability and reproduction are described in §12.

The semantic terminal theorems declare only `propext`, `Classical.choice` and `Quot.sound`. Counters and some elementary checks have fewer dependencies. Controlling the bytes used by the elaborator and the types checked by the kernel are complementary obligations.

The H100-3 distribution documents 207 modules of the consolidated core: 184 base modules and 23 copies reduced to the necessary declarations. It retains an explicit tactic adaptation in `PrefijoHorner`. This consolidation is not presented as a clean rebuild of the 300 historical modules. The ten additional modules have successful compilation receipts. The distributed recipe rebuilds the 207 and then the ten from fresh libraries.

The external reproduction documented in the technical materials was performed on Linux with Lean 4.36.0: 207 core modules and ten additional modules, all with exit code zero. An independent control examines 17 terminal theorems. The external AM-v1 supplement also documents exit code zero and the three standard axioms for its two terminal theorems. Editorial preparation checked receipts, source hashes and the 207 logs; it did not rerun Lean. No rebuild of the entire historical chain in Lean 4.35 is claimed. See §12 for access to data, sources and technical records, separated from editorial reports.

In that replica, two attempts failed for lack of memory; the third completed with one worker and swap. Approximately 15 GB of working memory for Circuito and 7,606 s for the core were observed, figures specific to that environment. Of the 207 objects, 198 were byte-for-byte identical to those distributed on Windows and nine differed, despite successful compilation of the same sources. The technical documentation available through §12 specifies versions, memory and separation of artifacts.

Three hashes fix the main mathematical objects:

| File | SHA-256 |
|---|---|
| `combinado-100.json` | `8e4e27ead6b83a68dcc44157f3b09cdaee86f3fed7d9692c9a046ee08ec84845` |
| `MOSAICO-100-AM.json` | `e42a0180c381e8583d445768d2868532f71aee34f1d068bbf1192c20750005e5` |
| `MOSAICO-100-AM-v1.json` | `65bfceac85ba3704e9187156cf7cbe29eb4438b2f579d13bad73451228c2770f` |

The case $e=501196$ decodes as INC, OUT and HALT: it outputs one and halts. The dossier retains the positive proof for $(501196,1)$ and exclusion of $(501196,4194305)$ in the final circuit, deduced from `ContraEjemplo23.espurio` and the equivalence `H23.Terminal.emision`. This second pair was a counterexample to an earlier reduction that retained a complement sum but lost a support constraint. Keeping it as a regression case distinguishes artifacts of the same cost with different semantics.

## 11. Relation to Jones and limits of the contribution

In [1, p. 338], subtraction is counted as a form of addition, and the cost of a system is distinguished from that of a single equation. In [2, p. 862], the measure includes additions, subtractions and products for checking a proposed solution. In [3, p. 553], subtraction is again described as signed addition. Eliminating subtractions therefore does not repair a historical prohibition: it provides a positive presentation more restrictive than the original integer evaluation.

Comparison requires distinguishing conventions. Theorem 1 counts gates of a DAG with reuse between equalities; its expanded expressions do not cost one hundred. Theorem 2 provides one hundred independent operations and removes this dependence on storage of computed results. Both versions supply, at no cost, fixed integer constants of arbitrary size encoding the interpreter table. A bound of one hundred is not established if constructing those constants from small coefficients is required. No historical contract identical in every one of these details has been identified; the AM presentation neither reconstructs the historical circuit nor retrospectively audits Jones's count.

Formalization of Diophantine relations has precedents that must be distinguished from a concrete operational bound. Carneiro [4] formalizes Diophantine representability of exponentiation in Lean, including results on Pell equations. Larchey-Wendling and Forster [5] mechanize DPRM in Coq through a chain involving Minsky machines and FRACTRAN. Bayer and David [6] formalize in Isabelle/HOL a quantitative construction of universal pairs concerning the number of unknowns and the degree, with a transfer theorem starting from a universal pair over the natural numbers. These certification objects differ from the gate budget of a fixed verifier. This comparison does not yield a claim to the first formalization of DPRM, Pell equations or universal representations, nor settle the priority of a specific certification of one hundred operations.

The constructions share positional encoding, masks, Pell relations and coefficient reading. The realization specified here uses an execution tiling, a three-band product and a system sharing the scale with the reading of a binomial parity. These differences describe the concrete object; they do not prove historical priority of each technique or their composition. The construction phase was kept documentarily separate from the later consultation of Jones. This process record proves neither absence of prior knowledge nor bibliographical novelty.

Define $m_{\mathrm{DAG}}$ as the minimum number of arithmetic gates among the verifiers of §2.2 that represent exactly the relation $\operatorname{Emite}$ for the numbering of §2.1, for all positive parameters. Additions, subtractions and products, reuse, and any finite number of positive witnesses and comparisons are allowed. Fixed integer constants of any size are zero-cost leaves; comparisons and domain conditions are not charged.

Define $m_{\mathrm{AM}}$ similarly, restricting the presentation to independent relations $a+b=c$ or $ab=c$ on supplied leaves, together with leaf comparisons, with positive witnesses and no reuse of computed results between equations. One operation is counted per arithmetic relation; the number of witnesses is not fixed in the minimization. Both classes are nonempty by Theorems 1 and 2, and their costs are natural numbers. Their minima therefore exist, and

$$m_{\mathrm{DAG}}\le100,\qquad m_{\mathrm{AM}}\le100.$$

The exact minimum in either class is not determined. The main contribution presented is the explicit and verifiable realization of the budget, with fixed parameters and semantics, literal data, proof in both directions and certified positive normalization. The specific priority of that realization and its certification requires further bibliographical assessment.

## 12. Data and code availability

The base scientific object is H100-3-REPRODUCIBLE.zip, SHA-256 `3932b8180cb010d785868a067a2a15be0b4bb7d504f20e11d3ab09c7e056ccba`. It contains the complete dependencies, JSON files, original scripts and compilation recipe. The editorial package v0.4 retains reading copies and does not replace it. Exact data and hashes are listed in [DISPONIBILIDAD-DATOS-Y-CODIGO.md](../../es/v0.4/DISPONIBILIDAD-DATOS-Y-CODIGO.md).

The external AM-v1 supplement is distributed with its literal source, provenance, compilation receipt and reproduction procedure. It is distinguished from the H100-3 seal. Review reports and editorial responses are management documentation; they do not substitute for the supplement's sources and technical records.

## References

[1] James P. Jones. *Three Universal Representations of Recursively Enumerable Sets*. The Journal of Symbolic Logic 43(2), 335–351, 1978. [DOI: 10.2307/2272832](https://doi.org/10.2307/2272832).

[2] James P. Jones. *Undecidable Diophantine Equations*. Bulletin of the American Mathematical Society, new series, 3(2), 859–862, 1980. [DOI: 10.1090/S0273-0979-1980-14832-6](https://doi.org/10.1090/S0273-0979-1980-14832-6).

[3] James P. Jones. *Universal Diophantine Equation*. The Journal of Symbolic Logic 47(3), 549–571, 1982. [DOI: 10.2307/2273588](https://doi.org/10.2307/2273588).

[4] Mario Carneiro. *A Lean Formalization of Matiyasevič’s Theorem*. 2018. [arXiv:1802.01795v1](https://arxiv.org/abs/1802.01795v1). This reference is used for its stated scope concerning exponentiation and Pell equations, not for a bound of one hundred gates.

[5] Dominique Larchey-Wendling and Yannick Forster. *Hilbert’s Tenth Problem in Coq*. FSCD 2019, LIPIcs 131, 27:1–27:20. [DOI: 10.4230/LIPIcs.FSCD.2019.27](https://doi.org/10.4230/LIPIcs.FSCD.2019.27).

[6] Jonas Bayer and Marco David. *A Formal Proof of Complexity Bounds on Diophantine Equations*. ITP 2025, LIPIcs 352, 3:1–3:18. [DOI: 10.4230/LIPIcs.ITP.2025.3](https://doi.org/10.4230/LIPIcs.ITP.2025.3).

## Mathematical supplements to this version

The linked supplements are English translations of the Spanish reference texts in version 0.4.

- [S1. Machine simulation, tiles, boundaries and transport](apendices/S1-SIMULACION-Y-MOSAICOS.md).
- [S2. Descent, anchor and extraction in the Pell relations](apendices/S2-PELL-Y-COEFICIENTES.md).
- [S3. Effective bridge to provability and formal scope](apendices/S3-PUENTE-EFECTIVO.md).
- [S4. The 226-instruction ROM](apendices/S4-ROM.md).
- [S5. Effective simulation of tapes by registers](apendices/S5-COMPILADOR-DE-CINTA.md).
- [S6. Hypotheses and correspondence between text and Lean](apendices/S6-MAPA-DE-DEMOSTRACION.md).

Supplements S1, S3, S4 and S5 retain their original arguments and add editorial clarifications of hypotheses where indicated. S2 develops the compressed arithmetic proof of v0.1. S6 organizes the formal correspondence. The provenance and issues of this revision are recorded outside the scientific body; the JSON files and Lean sources have not been modified. The manuscript package does not replace the complete H100-3 distribution needed for compilation.


## Appendix A. The 28 equalities and 45 witnesses

Let $e,p$ be wires 0 and 1. Both range over the strictly positive natural numbers. The 45 coordinates $v_1,\dots,v_{45}$ range over the same domain. Intermediate wires are evaluated in $\mathbb Z$. By definition, $\operatorname{MOSAICO}_{100}(e,p,\mathbf v)$ is the conjunction of E01 through E28 for **a single** assignment of these coordinates. An index pair $(a,b)$ instructs comparison of the values of wires $a,b$, numbered from zero as in the JSON.

### Polynomial abbreviations

The abbreviations in this table are substituted from top to bottom; their only arguments are leaves. $\Theta,K,C_0,C_E,C_S,h,K_o,K_t$ denote circuit constants. $h=D-1$ and $D=2^{22}$. Juxtaposition denotes multiplication and exponent 2 denotes squaring. The operation appendix identifies the gates computing each expression.

| Abbreviation | Expression |
|---|---|
| $d$ | $(e+p)^{2}+e$ |
| $H$ | $K_o\,(G+J)$ |
| $n$ | $G_w+J\,(X+J\,A)$ |
| $P$ | $2\,c+J\,(X_b+J\,H)$ |
| $m$ | $n+2\,P$ |
| $S$ | $s_{0}+s_{4}$ |
| $V$ | $S^{2}-1$ |
| $B$ | $(S-1)\,V\,s_{10}^{2}$ |
| $U$ | $s_{0}-s_{4}$ |
| $F$ | $V-U^{2}$ |
| $T$ | $J\,s_{23}$ |
| $Z$ | $F-(4\,s_{26}-3)\,T$ |

### Concrete comparisons

| Row | JSON wires | Equality |
|---|---|---|
| E01 | 60, 5 | $R-\Theta=g_r$ |
| E02 | 64, 6 | $R-d=g_d$ |
| E03 | 65, 3 | $R\,t=W$ |
| E04 | 66, 4 | $W\,u=J$ |
| E05 | 68, 69 | $G_w\,(R-1)=W-1$ |
| E06 | 70, 71 | $G\,(R-1)=J-1$ |
| E07 | 74, 11 | $d+(R-2)\,c=I$ |
| E08 | 75, 9 | $I+I_b=G_w$ |
| E09 | 76, 77 | $X+X_b=K\,G$ |
| E10 | 86, 82 | $K_t\,G+A=X\,(C_0+R\,C_E+W\,C_S)$ |
| E11 | 14, 98 | $X=W\,Q+G_w+h\,I$ |
| E12 | 108, 105 | $s_{0}^{2}-1=m\,(m+2)\,s_{1}^{2}$ |
| E13 | 18, 107 | $s_{1}=m\,J\,s_{2}$ |
| E14 | 109, 112 | $s_{3}^{2}=1+(s_{0}^{2}-1)\,s_{4}^{2}$ |
| E15 | 21, 113 | $s_{4}=m\,s_{5}$ |
| E16 | 117, 120 | $s_{6}^{2}=1+V\,s_{7}^{2}$ |
| E17 | 24, 121 | $s_{7}=s_{4}\,s_{8}$ |
| E18 | 122, 125 | $s_{9}^{2}=1+V\,s_{10}^{2}$ |
| E19 | 130, 133 | $s_{12}^{2}=1+B\,(B-2)\,s_{13}^{2}$ |
| E20 | 27, 134 | $s_{10}=s_{7}^{2}\,s_{14}$ |
| E21 | 30, 136 | $s_{13}=s_{9}\,s_{17}+s_{7}$ |
| E22 | 30, 138 | $s_{13}=m+s_{7}\,s_{18}$ |
| E23 | 139, 142 | $s_{19}^{2}=1+V\,s_{20}^{2}$ |
| E24 | 37, 144 | $s_{20}=n+m\,s_{21}$ |
| E25 | 145, 39 | $s_{6}-s_{20}=s_{22}$ |
| E26 | 150, 153 | $U\,s_{20}+s_{19}=F\,s_{24}+T$ |
| E27 | 157, 44 | $Z=s_{27}$ |
| E28 | 158, 45 | $T-Z=s_{28}$ |

E01–E06 force the radius to exceed both the threshold and the datum and fix the quotients and series. E07–E09 fix transport and the two complements. E10 measures colors and tile uniqueness. E11 links the selector remainder to the input. E12–E28 form the arithmetic subsystem: its inputs are $n,m,J$ and its witnesses are $s_0,\ldots,s_{28}$. E12 is a Pell norm equation because $(m+1)^2-1=m(m+2)$; so is E19, because $(B-1)^2-1=B(B-2)$. Since $s_{27},s_{28}>0$, E27–E28 give $0<Z<T$. The gate for E28 reuses the wire computing $Z$.

### The 45 coordinates

The first column numbers existential coordinates from one. Subscripts of $s$ number the subsystem's internal coordinates from zero, called `z0` through `z28` in the Lean source. Quotient expressions describe a witness's role in a solution and follow from the equalities by multiplication.

| Coordinate | Wire | Symbol | Role |
|---:|---:|---|---|
| 1 | 2 | $R$ | Packing radius of each cell; in a solution it is a power of two. |
| 2 | 3 | $W$ | Weight of a complete row of width $w$, equal to $R^w$. |
| 3 | 4 | $J$ | Weight of the $N$ cells, equal to $R^N$. |
| 4 | 5 | $g_r$ | Strict margin imposing $R>\Theta$. |
| 5 | 6 | $g_d$ | Strict margin imposing $R>d$. |
| 6 | 7 | $t$ | Positive quotient $W/R$. |
| 7 | 8 | $u$ | Positive quotient $J/W$. |
| 8 | 9 | $G_w$ | Series of ones $1+R+\cdots+R^{w-1}$ for the first row. |
| 9 | 10 | $G$ | Series of ones $1+R+\cdots+R^{N-1}$ for all sites. |
| 10 | 11 | $I$ | Input bits at first-row sites, with weights $R^i$. |
| 11 | 12 | $c$ | Half of the datum transport. The site representation gives $I=d+(R-2)c$. |
| 12 | 13 | $I_b$ | Positive complement of $I$ up to $G_w$. |
| 13 | 14 | $X$ | Global selection. The cell with tile index $j$ carries digit $D^j$. |
| 14 | 15 | $X_b$ | Selection complement within the set of allowed positions $KG$. |
| 15 | 16 | $A$ | Excess of the observation product over $K_tG$, subject to mask $H$. |
| 16 | 17 | $s_{0}$ | First coordinate of the first Pell pair, with base $m+1$. |
| 17 | 18 | $s_{1}$ | Second coordinate of that pair; E13 imposes its divisibility by $mJ$. |
| 18 | 19 | $s_{2}$ | Positive quotient of $s_1$ by $mJ$. |
| 19 | 20 | $s_{3}$ | First coordinate of the Pell pair with base $s_0$. |
| 20 | 21 | $s_{4}$ | Second coordinate of that pair and a term of modulus $F$. |
| 21 | 22 | $s_{5}$ | Positive quotient $s_4/m$. |
| 22 | 23 | $s_{6}$ | First coordinate of the first auxiliary pair with base $S$. |
| 23 | 24 | $s_{7}$ | Second coordinate of that pair and modulus of congruence E22. |
| 24 | 25 | $s_{8}$ | Positive quotient $s_7/s_4$. |
| 25 | 26 | $s_{9}$ | First coordinate of the second auxiliary pair with base $S$; modulus of E21. |
| 26 | 27 | $s_{10}$ | Second coordinate of that pair; a positive multiple of $s_7^2$. |
| 27 | 28 | $s_{11}$ | Free coordinate inherited from the subsystem parametrization; may be set to 1. |
| 28 | 29 | $s_{12}$ | First coordinate of the Pell pair with base $B-1$. |
| 29 | 30 | $s_{13}$ | Second coordinate of that pair, linked by E21 and E22. |
| 30 | 31 | $s_{14}$ | Positive quotient $s_{10}/s_7^2$. |
| 31 | 32 | $s_{15}$ | Free coordinate; may be set to 1. |
| 32 | 33 | $s_{16}$ | Free coordinate; may be set to 1. |
| 33 | 34 | $s_{17}$ | Positive quotient $(s_{13}-s_7)/s_9$. |
| 34 | 35 | $s_{18}$ | Positive quotient $(s_{13}-m)/s_7$. |
| 35 | 36 | $s_{19}$ | First coordinate of the last Pell pair with base $S$. |
| 36 | 37 | $s_{20}$ | Second coordinate of the last pair; E24 fixes remainder $n$ modulo $m$. |
| 37 | 38 | $s_{21}$ | Positive quotient $(s_{20}-n)/m$. |
| 38 | 39 | $s_{22}$ | Positive margin $s_6-s_{20}$. |
| 39 | 40 | $s_{23}$ | Positive factor making $T$ a multiple of $J$. |
| 40 | 41 | $s_{24}$ | Positive quotient in the decomposition $Us_{20}+s_{19}=Fs_{24}+T$. |
| 41 | 42 | $s_{25}$ | Free coordinate; may be set to 1. |
| 42 | 43 | $s_{26}$ | Positive integer rounding index. Its value fixes the factor $4s_{26}-3$. |
| 43 | 44 | $s_{27}$ | Lower slack of the rounding window; its value is $Z$. |
| 44 | 45 | $s_{28}$ | Upper slack of the rounding window; its value is $T-Z$. |
| 45 | 46 | $Q$ | Positive quotient after removing the seed row from selector $X$ modulo $W$. |

**Lemma B24.1 (faithfulness).** For every leaf assignment, each side of the 28 equalities represents the same polynomial as its endpoint in the JSON. Indeed, in the polynomial ring over the parameters, witnesses and eight symbolic constants, a leaf is associated with its indeterminate or integer. Given the polynomials of both operands of a gate, their coefficients are added or subtracted, or their monomials are convolved for multiplication. Induction on the wire index proves that polynomial evaluation commutes with interpreting the DAG. Applying the same expansion to the abbreviations and 28 rows gives identical coefficient dictionaries for every pair of corresponding endpoints. The reproducible algorithm of audit B performs the 56 exact comparisons. Polynomial equality over indeterminates then allows all constants to be specialized simultaneously to their certified values.

## Appendix B. Exact definition of the constants

The [final table of 1,289 tiles](../../es/v0.4/artefactos/fichas-102.json) accompanies this release. Together with the formulas in §5.1, it directly determines all constants. The historical algorithm below reconstructs that table from the preceding 1,287 tiles; that historical input belongs to the complete scientific distribution.

Let $t_j=(o_j,e'_j,n_j,s_j)$ be the west, east, north and south quadruple at position $j$ of the table, with $0\le j<q$. Notation $e'_j$ distinguishes the east side from parameter $e$. The order is part of the table specification. Fix $q=1289$, $M=461$, $D=2^{22}$ and

$$\Phi(f)=\sum_{j=0}^{q-1}f_jD^{q-1-j},\qquad a=D^{q-1},\qquad b=D^{3q-1},\qquad c=D^{5q-1}.$$

Here $a,b,c$ are local constants of this formula; the transport witness $c$ is defined in the equation appendix. For example, $\Phi(M-o)$ denotes $\Phi(j\mapsto M-o_j)$. The integer $K$ is a series of $q$ ones in base $D$. A selector digit $D^j$ shifts the coefficients of tile $j$ to positions $q-1,3q-1,5q-1$. This explains the powers used in the three fields. For $K_o$, digits $D-1$ cover the observed fields completely, and for $K_t$ the three digits are $1,M,M$.

| Wire | Name | Exact definition | Bits | Decimal digits | SHA-256 |
|---:|---|---|---:|---:|---|
| 47 | $1$ | $1$ | 1 | 1 | `6b86b273ff34fce19d6b804eff5a3f5747ada4eaa22f1d49c01e52ddb7875b4b` |
| 48 | $2$ | $2$ | 2 | 1 | `d4735e3a265e16eee03f59718b9b5d03019c07d8b6c51f90da3a666eec13ab35` |
| 49 | $\Theta$ | $D^{6q}$ | 170149 | 51220 | `9a133810ca9b7ad5f4be8ac19d00367e6b85fa0d884626fdfd645e46482251e4` |
| 50 | $K$ | $\sum_{j=0}^{q-1}D^j$ | 28337 | 8530 | `301771848cd0e00532caf26e062a64f38527805f2bf1e121147cae65bcd9c5f0` |
| 51 | $C_0$ | $K+D^{2q}\Phi(M-o)+D^{4q}\Phi(M-n)$ | 141777 | 42680 | `77b042b9097c40903ffb2014f67296f6337a100d5686da488727645da2936b45` |
| 52 | $C_E$ | $D^{2q}\Phi(e')$ | 85015 | 25593 | `b2df26c1deb72f584d6fee74ca8b955d806d3dcc9c30bbe94d8d05b650d94c43` |
| 53 | $C_S$ | $D^{4q}\Phi(s)$ | 141777 | 42680 | `27858084dd5c81e95cf1379326058261163e796fc901a5edb0033c6e633feaed` |
| 54 | $h$ | $D-1$ | 22 | 7 | `5f06f5e95c8c81f42f04cfad5e9e5fe78cf8e6409e1613cc0ff8915864eaf492` |
| 55 | $K_o$ | $(D-1)(a+b+c)$ | 141790 | 42684 | `fba7a6a4c09771f055d4b6ac34e935d1a35238e97dca98476cd5fd0e90649b15` |
| 56 | $K_t$ | $a+M(b+c)$ | 141777 | 42680 | `0fe28d66f1472873efcffff98936c2fe1bfa3d97a697c7de1cccaf904c8234c2` |
| 57 | $4$ | $4$ | 3 | 1 | `4b227777d4dd1fc61c6f884f48641d02b4d121d3fd328cb08b5531fcacdabf8a` |
| 58 | $3$ | $3$ | 2 | 1 | `4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce` |

Each individual hash is taken over the ASCII bytes of the integer's canonical decimal representation, without a prefix, spaces or line terminator. A JSON file's hash is taken over its complete bytes.

### Reconstruction algorithm

1. Read the literal appendix of 1287 quadruples for MOSAICO-104, `H100-2.2/continuacion-119/prefijo/pistas/fichas.json`. Start the new list with $(0,0,0,460)$ and $(0,0,0,461)$. Traverse the old list in order; for each $(o,e',n,s)$ append $(o,e',n+460,s)$ if $n=0$ or $n=1$, and append the old quadruple otherwise. The resulting list matches `H100-2.3/via-a/fichas-102.json` entry by entry.
2. For each of the four value vectors $M-o_j,e'_j,M-n_j,s_j$, initialize an integer accumulator at zero. For $j=0,\ldots,1288$, multiply the accumulator by $D$ and add component $j$. After $k$ steps it contains $\sum_{j<k}f_jD^{k-1-j}$ by induction on $k$. The final value is $\Phi(f)$.
3. Compute $a,b,c$, the series of ones $K=(D^q-1)/(D-1)$ and the twelve expressions in table order. Compare their integers one by one with the array `constantes`. The independent program uses arbitrary-precision integer arithmetic. The description of 104 and its table specify the interpreter tiles used as the starting point.

**Lemma B24.3 (uniformity of leaves).** The starting list is given in full by the literal appendix. The two new tiles, color transformation, loop bounds and base $D$ are fixed. Horner induction proves that the algorithm produces the stated expressions. Comparing them with the twelve literal integers certifies their values for any assignment of the variable leaves. Reproduction receives no parameters from an execution. In the circuit each of these integers is a leaf.

SHA-256 of the 104 table: `e9097aac3c3b836261921118b437bcf9c32f1c83913be1e21b75b46ffc515a4a`. SHA-256 of the final table: `f7dd879d7a3d5f589ddd39e5090afffd3747c7aeeb45dc60d065fd10ffb5809c`.

From the root of the complete H100-3 scientific extraction, `python -X utf8 -B H100-2.4/auditores/B/auditar.py` reconstructs the table and constants, checks the system's 56 sides and runs the alteration controls.

## Appendix C. The one hundred operations of the original circuit

Identifiers P001–P100 follow the literal order of the array `puertas`. Gate P001 produces wire 59 and P100 produces wire 158. The operand column preserves both repeated references and subtraction order. Dependencies list the immediate predecessor gates supplying operands. The last column includes every comparison reachable along any DAG path.

| Leaf | Content |
|---|---|
| 0 | $e$ |
| 1 | $p$ |
| 2 | $R$ |
| 3 | $W$ |
| 4 | $J$ |
| 5 | $g_r$ |
| 6 | $g_d$ |
| 7 | $t$ |
| 8 | $u$ |
| 9 | $G_w$ |
| 10 | $G$ |
| 11 | $I$ |
| 12 | $c$ |
| 13 | $I_b$ |
| 14 | $X$ |
| 15 | $X_b$ |
| 16 | $A$ |
| 17 | $s_{0}$ |
| 18 | $s_{1}$ |
| 19 | $s_{2}$ |
| 20 | $s_{3}$ |
| 21 | $s_{4}$ |
| 22 | $s_{5}$ |
| 23 | $s_{6}$ |
| 24 | $s_{7}$ |
| 25 | $s_{8}$ |
| 26 | $s_{9}$ |
| 27 | $s_{10}$ |
| 28 | $s_{11}$ |
| 29 | $s_{12}$ |
| 30 | $s_{13}$ |
| 31 | $s_{14}$ |
| 32 | $s_{15}$ |
| 33 | $s_{16}$ |
| 34 | $s_{17}$ |
| 35 | $s_{18}$ |
| 36 | $s_{19}$ |
| 37 | $s_{20}$ |
| 38 | $s_{21}$ |
| 39 | $s_{22}$ |
| 40 | $s_{23}$ |
| 41 | $s_{24}$ |
| 42 | $s_{25}$ |
| 43 | $s_{26}$ |
| 44 | $s_{27}$ |
| 45 | $s_{28}$ |
| 46 | $Q$ |
| 47 | $1$ |
| 48 | $2$ |
| 49 | $\Theta$ |
| 50 | $K$ |
| 51 | $C_0$ |
| 52 | $C_E$ |
| 53 | $C_S$ |
| 54 | $h$ |
| 55 | $K_o$ |
| 56 | $K_t$ |
| 57 | $4$ |
| 58 | $3$ |

### Listing in evaluation order

| Gate | Operation | Operand 1 | Operand 2 | Result wire | Immediate gate dependencies | Equalities using it |
|---|---|---:|---:|---:|---|---|
| P001 | × | 48 | 12 | 59 | Leaves only | E12, E13, E15, E22, E24 |
| P002 | − | 2 | 49 | 60 | Leaves only | E01 |
| P003 | + | 0 | 1 | 61 | Leaves only | E02, E07 |
| P004 | × | 61 | 61 | 62 | P003 | E02, E07 |
| P005 | + | 62 | 0 | 63 | P004 | E02, E07 |
| P006 | − | 2 | 63 | 64 | P005 | E02 |
| P007 | × | 2 | 7 | 65 | Leaves only | E03 |
| P008 | × | 3 | 8 | 66 | Leaves only | E04 |
| P009 | − | 2 | 47 | 67 | Leaves only | E05, E06 |
| P010 | × | 9 | 67 | 68 | P009 | E05 |
| P011 | − | 3 | 47 | 69 | Leaves only | E05 |
| P012 | × | 10 | 67 | 70 | P009 | E06 |
| P013 | − | 4 | 47 | 71 | Leaves only | E06 |
| P014 | − | 2 | 48 | 72 | Leaves only | E07 |
| P015 | × | 72 | 12 | 73 | P014 | E07 |
| P016 | + | 63 | 73 | 74 | P005, P015 | E07 |
| P017 | + | 11 | 13 | 75 | Leaves only | E08 |
| P018 | + | 14 | 15 | 76 | Leaves only | E09 |
| P019 | × | 50 | 10 | 77 | Leaves only | E09 |
| P020 | × | 3 | 53 | 78 | Leaves only | E10 |
| P021 | × | 2 | 52 | 79 | Leaves only | E10 |
| P022 | + | 51 | 79 | 80 | P021 | E10 |
| P023 | + | 80 | 78 | 81 | P020, P022 | E10 |
| P024 | × | 14 | 81 | 82 | P023 | E10 |
| P025 | + | 10 | 4 | 83 | Leaves only | E12, E13, E15, E22, E24 |
| P026 | × | 55 | 83 | 84 | P025 | E12, E13, E15, E22, E24 |
| P027 | × | 56 | 10 | 85 | Leaves only | E10 |
| P028 | + | 85 | 16 | 86 | P027 | E10 |
| P029 | × | 4 | 16 | 87 | Leaves only | E12, E13, E15, E22, E24 |
| P030 | + | 87 | 14 | 88 | P029 | E12, E13, E15, E22, E24 |
| P031 | × | 4 | 88 | 89 | P030 | E12, E13, E15, E22, E24 |
| P032 | + | 89 | 9 | 90 | P031 | E12, E13, E15, E22, E24 |
| P033 | × | 4 | 84 | 91 | P026 | E12, E13, E15, E22, E24 |
| P034 | + | 91 | 15 | 92 | P033 | E12, E13, E15, E22, E24 |
| P035 | × | 4 | 92 | 93 | P034 | E12, E13, E15, E22, E24 |
| P036 | + | 93 | 59 | 94 | P001, P035 | E12, E13, E15, E22, E24 |
| P037 | × | 54 | 11 | 95 | Leaves only | E11 |
| P038 | + | 9 | 95 | 96 | P037 | E11 |
| P039 | × | 3 | 46 | 97 | Leaves only | E11 |
| P040 | + | 97 | 96 | 98 | P038, P039 | E11 |
| P041 | × | 48 | 94 | 99 | P036 | E12, E13, E15, E22, E24 |
| P042 | + | 90 | 99 | 100 | P032, P041 | E12, E13, E15, E22, E24 |
| P043 | + | 48 | 100 | 101 | P042 | E12 |
| P044 | × | 100 | 101 | 102 | P042, P043 | E12 |
| P045 | × | 17 | 17 | 103 | Leaves only | E12, E14 |
| P046 | × | 18 | 18 | 104 | Leaves only | E12 |
| P047 | × | 102 | 104 | 105 | P044, P046 | E12 |
| P048 | × | 4 | 19 | 106 | Leaves only | E13 |
| P049 | × | 100 | 106 | 107 | P042, P048 | E13 |
| P050 | − | 103 | 47 | 108 | P045 | E12, E14 |
| P051 | × | 20 | 20 | 109 | Leaves only | E14 |
| P052 | × | 21 | 21 | 110 | Leaves only | E14 |
| P053 | × | 108 | 110 | 111 | P050, P052 | E14 |
| P054 | + | 47 | 111 | 112 | P053 | E14 |
| P055 | × | 100 | 22 | 113 | P042 | E15 |
| P056 | + | 17 | 21 | 114 | Leaves only | E16, E18, E19, E23, E26, E27, E28 |
| P057 | × | 114 | 114 | 115 | P056 | E16, E18, E19, E23, E26, E27, E28 |
| P058 | − | 115 | 47 | 116 | P057 | E16, E18, E19, E23, E26, E27, E28 |
| P059 | × | 23 | 23 | 117 | Leaves only | E16 |
| P060 | × | 24 | 24 | 118 | Leaves only | E16, E20 |
| P061 | × | 116 | 118 | 119 | P058, P060 | E16 |
| P062 | + | 47 | 119 | 120 | P061 | E16 |
| P063 | × | 21 | 25 | 121 | Leaves only | E17 |
| P064 | × | 26 | 26 | 122 | Leaves only | E18 |
| P065 | × | 27 | 27 | 123 | Leaves only | E18, E19 |
| P066 | × | 116 | 123 | 124 | P058, P065 | E18, E19 |
| P067 | + | 47 | 124 | 125 | P066 | E18 |
| P068 | − | 114 | 47 | 126 | P056 | E19 |
| P069 | × | 126 | 124 | 127 | P066, P068 | E19 |
| P070 | − | 127 | 48 | 128 | P069 | E19 |
| P071 | × | 127 | 128 | 129 | P069, P070 | E19 |
| P072 | × | 29 | 29 | 130 | Leaves only | E19 |
| P073 | × | 30 | 30 | 131 | Leaves only | E19 |
| P074 | × | 129 | 131 | 132 | P071, P073 | E19 |
| P075 | + | 47 | 132 | 133 | P074 | E19 |
| P076 | × | 118 | 31 | 134 | P060 | E20 |
| P077 | × | 26 | 34 | 135 | Leaves only | E21 |
| P078 | + | 135 | 24 | 136 | P077 | E21 |
| P079 | × | 24 | 35 | 137 | Leaves only | E22 |
| P080 | + | 100 | 137 | 138 | P042, P079 | E22 |
| P081 | × | 36 | 36 | 139 | Leaves only | E23 |
| P082 | × | 37 | 37 | 140 | Leaves only | E23 |
| P083 | × | 116 | 140 | 141 | P058, P082 | E23 |
| P084 | + | 47 | 141 | 142 | P083 | E23 |
| P085 | × | 100 | 38 | 143 | P042 | E24 |
| P086 | + | 90 | 143 | 144 | P032, P085 | E24 |
| P087 | − | 23 | 37 | 145 | Leaves only | E25 |
| P088 | − | 17 | 21 | 146 | Leaves only | E26, E27, E28 |
| P089 | × | 146 | 146 | 147 | P088 | E26, E27, E28 |
| P090 | − | 116 | 147 | 148 | P058, P089 | E26, E27, E28 |
| P091 | × | 146 | 37 | 149 | P088 | E26 |
| P092 | + | 149 | 36 | 150 | P091 | E26 |
| P093 | × | 148 | 41 | 151 | P090 | E26 |
| P094 | × | 4 | 40 | 152 | Leaves only | E26, E27, E28 |
| P095 | + | 151 | 152 | 153 | P093, P094 | E26 |
| P096 | × | 57 | 43 | 154 | Leaves only | E27, E28 |
| P097 | − | 154 | 58 | 155 | P096 | E27, E28 |
| P098 | × | 155 | 152 | 156 | P094, P097 | E27, E28 |
| P099 | − | 148 | 156 | 157 | P090, P098 | E27, E28 |
| P100 | − | 152 | 157 | 158 | P094, P099 | E28 |

### Checking the count

SHA-256 of the original JSON: `8e4e27ead6b83a68dcc44157f3b09cdaee86f3fed7d9692c9a046ee08ec84845`.
**Lemma B24.2 (structure and cost).** There are two parameters, 45 witness leaves and 12 constant leaves. For each row producing $i=59,\ldots,158$, the verifier checks that the operator belongs to $\{+,-,\times\}$ and that $0\le a,b<i$. The strict inequality proves acyclicity. It also checks that all indices of the 28 comparisons lie between 0 and 158. To obtain the last column, mark each endpoint with its equality number and traverse wires in descending order, passing their marks to both operands. In that order all successors of a wire have already passed their marks to it. By induction, on completion each wire's set consists exactly of the comparisons using it. All 100 gate sets are nonempty.

The direct count distinguishes 28 additions, 16 subtractions and 56 multiplications. The total is 100.

Each binary gate costs one, including squares and multiplication by constants. A leaf read multiple times retains its value, and a gate result may be distributed to several successors. Parameters and witnesses are supplied as leaves, constants are fixed integers, and comparisons apply to already computed wires. The witness domain is part of the quantification. Consequently, neither leaf bit sizes nor reading operations, selecting a witness or checking positivity add gates to this DAG. Multiprecision arithmetic algorithms have their own bit cost; the theorem counts gates in model v1.

## Appendix D. The one hundred AM relations

Identifiers 0–158 retain the notation of the original circuit in Appendix C. Here they denote supplied leaves: the parameters, twelve constants and 145 positive variables. At wires 146 and 149 the magnitude of the original negative value is supplied. Each row represents $w_a+w_b=w_c$ or $w_aw_b=w_c$. Parameter and constant wires are interpreted with their fixed values. The concrete verifier renumbers these leaves as in §8 and computes each operation at a new gate.

| Relation | Operation | $a$ | $b$ | $c$ | Original wire |
|---|:---:|---:|---:|---:|---:|
| A001 | × | 48 | 12 | 59 | 59 |
| A002 | + | 49 | 60 | 2 | 60 |
| A003 | + | 0 | 1 | 61 | 61 |
| A004 | × | 61 | 61 | 62 | 62 |
| A005 | + | 62 | 0 | 63 | 63 |
| A006 | + | 63 | 64 | 2 | 64 |
| A007 | × | 2 | 7 | 65 | 65 |
| A008 | × | 3 | 8 | 66 | 66 |
| A009 | + | 47 | 67 | 2 | 67 |
| A010 | × | 9 | 67 | 68 | 68 |
| A011 | + | 47 | 69 | 3 | 69 |
| A012 | × | 10 | 67 | 70 | 70 |
| A013 | + | 47 | 71 | 4 | 71 |
| A014 | + | 48 | 72 | 2 | 72 |
| A015 | × | 72 | 12 | 73 | 73 |
| A016 | + | 63 | 73 | 74 | 74 |
| A017 | + | 11 | 13 | 75 | 75 |
| A018 | + | 14 | 15 | 76 | 76 |
| A019 | × | 50 | 10 | 77 | 77 |
| A020 | × | 3 | 53 | 78 | 78 |
| A021 | × | 2 | 52 | 79 | 79 |
| A022 | + | 51 | 79 | 80 | 80 |
| A023 | + | 80 | 78 | 81 | 81 |
| A024 | × | 14 | 81 | 82 | 82 |
| A025 | + | 10 | 4 | 83 | 83 |
| A026 | × | 55 | 83 | 84 | 84 |
| A027 | × | 56 | 10 | 85 | 85 |
| A028 | + | 85 | 16 | 86 | 86 |
| A029 | × | 4 | 16 | 87 | 87 |
| A030 | + | 87 | 14 | 88 | 88 |
| A031 | × | 4 | 88 | 89 | 89 |
| A032 | + | 89 | 9 | 90 | 90 |
| A033 | × | 4 | 84 | 91 | 91 |
| A034 | + | 91 | 15 | 92 | 92 |
| A035 | × | 4 | 92 | 93 | 93 |
| A036 | + | 93 | 59 | 94 | 94 |
| A037 | × | 54 | 11 | 95 | 95 |
| A038 | + | 9 | 95 | 96 | 96 |
| A039 | × | 3 | 46 | 97 | 97 |
| A040 | + | 97 | 96 | 98 | 98 |
| A041 | × | 48 | 94 | 99 | 99 |
| A042 | + | 90 | 99 | 100 | 100 |
| A043 | + | 48 | 100 | 101 | 101 |
| A044 | × | 100 | 101 | 102 | 102 |
| A045 | × | 17 | 17 | 103 | 103 |
| A046 | × | 18 | 18 | 104 | 104 |
| A047 | × | 102 | 104 | 105 | 105 |
| A048 | × | 4 | 19 | 106 | 106 |
| A049 | × | 100 | 106 | 107 | 107 |
| A050 | + | 47 | 108 | 103 | 108 |
| A051 | × | 20 | 20 | 109 | 109 |
| A052 | × | 21 | 21 | 110 | 110 |
| A053 | × | 108 | 110 | 111 | 111 |
| A054 | + | 47 | 111 | 112 | 112 |
| A055 | × | 100 | 22 | 113 | 113 |
| A056 | + | 17 | 21 | 114 | 114 |
| A057 | × | 114 | 114 | 115 | 115 |
| A058 | + | 47 | 116 | 115 | 116 |
| A059 | × | 23 | 23 | 117 | 117 |
| A060 | × | 24 | 24 | 118 | 118 |
| A061 | × | 116 | 118 | 119 | 119 |
| A062 | + | 47 | 119 | 120 | 120 |
| A063 | × | 21 | 25 | 121 | 121 |
| A064 | × | 26 | 26 | 122 | 122 |
| A065 | × | 27 | 27 | 123 | 123 |
| A066 | × | 116 | 123 | 124 | 124 |
| A067 | + | 47 | 124 | 125 | 125 |
| A068 | + | 47 | 126 | 114 | 126 |
| A069 | × | 126 | 124 | 127 | 127 |
| A070 | + | 48 | 128 | 127 | 128 |
| A071 | × | 127 | 128 | 129 | 129 |
| A072 | × | 29 | 29 | 130 | 130 |
| A073 | × | 30 | 30 | 131 | 131 |
| A074 | × | 129 | 131 | 132 | 132 |
| A075 | + | 47 | 132 | 133 | 133 |
| A076 | × | 118 | 31 | 134 | 134 |
| A077 | × | 26 | 34 | 135 | 135 |
| A078 | + | 135 | 24 | 136 | 136 |
| A079 | × | 24 | 35 | 137 | 137 |
| A080 | + | 100 | 137 | 138 | 138 |
| A081 | × | 36 | 36 | 139 | 139 |
| A082 | × | 37 | 37 | 140 | 140 |
| A083 | × | 116 | 140 | 141 | 141 |
| A084 | + | 47 | 141 | 142 | 142 |
| A085 | × | 100 | 38 | 143 | 143 |
| A086 | + | 90 | 143 | 144 | 144 |
| A087 | + | 37 | 145 | 23 | 145 |
| A088 | + | 17 | 146 | 21 | 146 |
| A089 | × | 146 | 146 | 147 | 147 |
| A090 | + | 147 | 148 | 116 | 148 |
| A091 | × | 146 | 37 | 149 | 149 |
| A092 | + | 149 | 150 | 36 | 150 |
| A093 | × | 148 | 41 | 151 | 151 |
| A094 | × | 4 | 40 | 152 | 152 |
| A095 | + | 151 | 152 | 153 | 153 |
| A096 | × | 57 | 43 | 154 | 154 |
| A097 | + | 58 | 155 | 154 | 155 |
| A098 | × | 155 | 152 | 156 | 156 |
| A099 | + | 156 | 157 | 148 | 157 |
| A100 | + | 157 | 158 | 152 | 158 |

The 28 pairs in Appendix A are added to these one hundred relations with exactly the same identifiers. The artifact [MOSAICO-100-AM.json](../../es/v0.4/artefactos/MOSAICO-100-AM.json) includes them. Its [AM-v1 materialization](../../es/v0.4/artefactos/MOSAICO-100-AM-v1.json) contains the one hundred independent gates and 128 comparisons.