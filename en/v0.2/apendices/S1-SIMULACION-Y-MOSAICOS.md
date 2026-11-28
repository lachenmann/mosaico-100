> Mathematical supplement originating in `H100-2.4/auditores/A/PRUEBA.md`. The arguments of the sealed edition are retained; only links and formula delimiters are adapted.

# From the outputting program to the MOSAICO-100 system

Fix two strictly positive natural numbers $e,p$. All choices depending on them in this proof construct **witnesses**. The 226-instruction ROM, the table of 1,289 tiles and the circuit coefficients are fixed before those choices. The [ROM](S4-ROM.md) gives the complete listing, numbered from zero.

## A1. Public machine and recognition of an output

A positive integer is written in binary as $1b_0\ldots b_{m-1}$, read from left to right. The first one is the transport sentinel. A natural-number field $a$ is $1^a0$. The first program field is its length $n$, with $n>0$. Each of the $n$ instructions has one of the following formats. Jump destinations lie between 0 and $n-1$; no bits may remain at the end.

| Fields | Transition from the bank $B:\mathbb N\to\mathbb N$ |
|---|---|
| $0$ | Halt |
| $1,r,j$ | Write $B(r)+1$ at $r$ and continue at $j$ |
| $2,r,u,v$ | If $B(r)=0$, continue at $u$. Otherwise write $B(r)-1$ and continue at $v$ |
| $3,r,j$ | If $B(r)>0$, output it. Continue at $j$ with the same bank |

The initial bank is identically zero and the initial counter is 0. $\operatorname{Emite}(e,p)$ asserts the existence of a finite prefix whose last step outputs $p$ according to this table. For an invalid code the relation is false. Positive integers used as proposition codes likewise contain an initial sentinel. No step of the proof needs to decide whether the payload is a sentence of a particular grammar.

**Lemma A1.** From PC 0 and the internal bank $R_0=e,R_1=p,R_i=0\ (i>1)$, the finite machine formed by the first 213 ROM instructions reaches terminal 211 exactly when $\operatorname{Emite}(e,p)$.

**Proof.** Internal instructions increment and jump, conditionally decrement, jump without writing, or are terminal. There are 40 physical registers. We separate three interpreter operations.

1. **Decode without losing the text.** A loop decrementing $a$ and incrementing $b$ until $a=0$ transforms $(a,b)$ into $(0,b+a)$. If it also accumulates one unit in an initially zero auxiliary, returning that auxiliary to $a$ performs an additive copy. Doubling into an empty auxiliary and returning it performs $a\mapsto2a$. Two successive decrements per iteration, incrementing an auxiliary for each pair and retaining a separate bit for the final odd unit, perform Euclidean division by two. These assertions are proved by subtracting a unit, or a pair, and inducting on the remaining counter. Transfer auxiliaries return to zero.

   PCs 0–15 start with accumulator $R_2=1$. They successively divide $e$ by two and append each remainder to the accumulator by doubling and addition, except for the final one, the sentinel. After $k$ appends its bits, from low to high, are the $k$ removed bits in reverse order, followed by the sentinel. Thus $R_6$, the tape prepared at 16–19, can be read by division by two **in public order**. For an empty payload the tape is 1. Routine 122–137 divides by two, rejects if the sentinel has been consumed, counts ones in $R_8$ and returns at the first zero. For $1^a0$ it makes $a+1$ passes and leaves the exact tail. For a sequence of ones without a zero it terminates at 212. Each return has its own flag, raised at the call and consumed by a decrement in the dispatcher; no routine calls another routine with the same flag pending.

   At 20–26, $n>0$ is stored in $R_9$, the read-only body in $R_{10}$ and $1+pc$ in $R_{11}$, initially 1. On each pass 27–83, the body and $n$ are copied to the tape and counter. While rows remain, addresses 38–65 zero the four current fields, read an opcode, reject upon consuming a fourth unit, and read zero, two or three operands according to the opcode. For DEC, flag $R_{19}$ requires the second destination. Routine 138–154 removes units in parallel from copies of the destination and $n$; it accepts precisely when a unit of $n$ remains as the destination copy ends. PCs 66–81 decrement the search to zero, save the fields in $R_{25},\ldots,R_{28}$ on the pass making it zero, and still consume all other instructions. By induction on rows read, after $k$ rows the tape contains their suffix, $n-k$ rows remain, and, if the selected index has been passed, the saved fields are those of that index. The proof uses the fact that the quadruple is overwritten only at the search transition from 1 to 0. At 82–83, two successive decrements check that the residual tape is exactly 1. Thus any error, including one after the selected index, leads to rejection. A valid pass delivers the fields for the public PC at 84.
2. **Represent memory with unbounded indices.** The empty stack is encoded by 0, and prepending $v$ to a stack $s$ gives $2^v(2s+1)$. To pop, if $s=0$, return head 0 and tail 0. For a positive value, the number of exact divisions by two gives the head; removing the odd bit as well gives the tail. This inverts the insertion formula by uniqueness of quotient and remainder. We interpret each stack as its sequence of heads padded with zeros. These operations on $R_{39}$ for memory and $R_{36}$ for the prefix occupy 155–183 and 184–210 respectively. Pushing doubles the stack, increments it, and doubles once per unit of $R_{32}$, exhausting that register. Popping counts low zeros in that register until the first one is removed. The empty case exits immediately. At 85–88 a head is popped and transferred to the prefix for each unit of the external index; induction gives the preceding values in reverse order and the suffix beginning at the requested register. At 89 its value is popped. At 115–121 the written value is reinserted and prefix heads are returned, now in reverse popping order. This preserves all reads except the modified one, even when writing extended the explicit part with zeros.
3. **Simulate a step and terminate.** Dispatcher 84 rejects HALT. At 90–91, two decrements of the remaining opcode distinguish INC, DEC and OUT. PC 108 increments the value and uses the sole destination. PC 109 performs the DEC test and decrement, choosing $u$ if zero and $v$ otherwise. At 92–107, copies of the value and $p$ are exhausted simultaneously to compare them. The output value matches if and only if execution enters 211; since $p>0$, the comparison never accepts a silent output. If they differ, both auxiliaries are cleared and $u$ is used. In all continuing cases the new index plus one is set, memory is reassembled, and a new pass over the same body begins. Passes are called with division, copying and comparison auxiliaries zero, prefix empty and return flags consumed. This holds at entry and is restored by transfer loops, both comparator branches and prefix clearing. Old partial copies of fields are not consulted before replacement when selecting the next instruction.

Every segment mentioned is finite because the number of fields, a natural counter, a prefix length or the integer being divided by two decreases. Induction on public steps reaches 211 at the first matching output. Conversely, consider a finite path to 211. Its states are uniquely determined by instructions and register values. The initial pass must validate the program, since 212 is terminal. When a public step continues, consuming its segment strictly reduces the number of remaining physical steps. Induction on that number reaches a matching OUT. Earlier halting would be incompatible with terminal 211. This also proves the lemma for invalid codes and infinite executions that output only other values.

## A2. Placing two parameters in the bank using one word

Set $v=(e+p)^2+e$. PCs 213–225 initially receive $R_0=v$ and the other 39 registers zero. Write $x,k,o,t$ for $R_0,\ldots,R_3$. At 214, when attempting to cross the next square, $x=v-k^2,\ o=2k+1,\ t=0$. Initialization 213 establishes the first case. PCs 214–216 try to remove $o$ units from $x$, incrementing $t$ for each success. If enough units exist, $x=v-(k+1)^2$; 217–221 increment $k$, return $t$ to $o$ and add 2. Otherwise, 222 empties the rest of $o$ and 223–225 return $t$ to $x$, removing a unit from $k$ for each transferred unit. The first square that cannot be crossed is $(e+p+1)^2$ because $0<e<2(e+p)+1$. On that pass $k=e+p,t=e$; decrementing $k$ always has sufficient balance. PC 0 is reached with $x=e,k=p,o=t=0$ and the other registers untouched. Finitely many squares are crossed. By determinism, every accepting path starting at 213 contains this prologue. In particular, the word computed by the first three pairing operations suffices to apply A1.

## A3. A finite register transducer

A tile is a quadruple of natural numbers in west, east, north, south order. Before adding the seed, we describe the alphabet of 1,287 old tiles. A row encodes 40 registers as 40 nonempty bit groups, least significant bit first. Groups may differ in length. The first bit of the entire row has color $7+2pc+b$; the first bit of each of the other 39 groups has $5+b$; remaining bits have $3+b$. Horizontally, the separator between two ordinary rows is 124.

**Tile construction rules.** Given a PC and header bit, the initial tile of an ordinary instruction reads west 124 and writes the destination header with the new bit to the south. Horizontal states are $1=$copy, $2=$carry, $3=$borrow, $4=$zero test, $5=$erase. Waiting in mode $m$ with $k$ marks still pending has code $6+39m+k-1$, $1\le k\le39$. Modes $m=0,1,2$ are increment, positive decrement and testing. If the target register is $r>0$, the header bit is copied and waiting $(m,r)$ begins. If it is 0, action is taken on that bit immediately. An unconditional jump copies the bit and enters copy mode. DEC separately proposes the testing and borrowing destinations. Terminal 211 starts erasure, writing south zero; 212 has no header.

At an interior position, any existing mark is retained. Copy reproduces the bit, and erase writes color zero at every position. Waiting reproduces the bit and remains unchanged away from a mark; at a mark with $k>1$ it decreases $k$; at the last mark it activates the mode on that same bit. A carry writes $1-b$ and persists if $b=1$, switching to copy if $b=0$. A borrow writes $1-b$ and persists if $b=0$, switching to copy if $b=1$. Neither can read a new mark while the debt remains pending. Testing requires a zero bit within its register; at the next mark it switches to copy and reproduces that mark's bit. If the outgoing state is copy, test or erase, a closing tile is also allowed, replacing east by 124 for positive south or by 0 for zero south.

The initialization row has additional tiles. At the first site west 0 and north $b\in\{0,1\}$ write south $7+2\cdot213+b$ and east 125. In state $125+k$, south $3+b$ may be copied while retaining that state if $k=0$ or $b=0$. For $k<39$, north zero may emit mark 5 and raise the state to $126+k$. When writing mark 39, or copying with $k=39$, closure with east 124 is allowed. The old table is the set of all these quadruples, ordered lexicographically.

**Lemma A3, reading a row.** Starting from a correct header and 39 marks, every complete ordinary sweep ending at boundary 124 executes the PC instruction and preserves lengths. For a natural-number step whose result is representable in those groups, such a sweep exists. Indeed, waiting counts only marks; by induction on the length read, copy leaves bits unchanged, carry converts exactly the initial run of ones to zeros, and borrow converts the initial run of zeros to ones. Resolving the debt flips the next bit. In an overflow or attempted decrement of zero, the debt cannot cross the mark or produce closure. Testing can close its register only if all bits read were zero. This excludes the wrong branch and also proves existence by following the tiles in the same order. This includes one-bit groups, register zero already processed in the header, and register 39 directly followed by the boundary. Premature ordinary closure exposes 124 to an ordinary north color without a header, blocking the next step. Extending a row without closing would require an interior state to admit the next row's header, which the colors exclude. Erasure starts only at 211 and is the only way to produce east zero in an execution row.

**A4, prefixes.** Given $0<w\le N$, a raster is a list of $N$ tiles. The west of each site $i$ matches the east of $i-1$ (zero at $i=0$); north at $i\ge w$ matches south at $i-w$. The top boundary is specified at $i<w$. We require **only** east zero at $N-1$ and south zero at $N-w$. In particular, $w$ need not divide $N$.

For the old table and a bit top boundary, the first row necessarily begins with initialization. It cannot close before $w$, since 124 does not admit those top bits. Nor can it extend into the header appearing at $w$. A purported end inside initialization would lack east zero. By the rules for its 39 cuts, the whole row forms an initial bank with PC 213, whose first register contains the binary top value and whose other registers are zero: only zeros are read after the first mark. A3 then applies row by row until the first erasure. Without erasure, every row closure would have east 124 and every ordinary interior site positive east, contradicting the final horizontal boundary; a rejection header would block the traversal. A spurious initialization start requires west zero, which inside execution presupposes earlier erasure. An incomplete final row also cannot cut off before acceptance, since its final east must be zero. Thus PC 211 is reached. Conversely, for a finite trajectory to 211, choose a word length containing all values of its forty registers and a free high bit of the input. That length may be used for all 40 groups, with $w$ their sum. Initialization, each step and finally a full erasure row produce an old raster with zero bottom. This explains why a single vertical observation at site $N-w$ suffices in the circuit.

## A5. Seeds and zero top boundary

Prepend the two tiles $(0,0,0,460+b)$ for $b=0,1$, in that order. Then copy the old table in order, changing only north to $\mu(n)=460+n$ if $n<2$, and to $n$ otherwise. The indices of the two seeds are therefore the bits themselves. The A3 rules give 1,287 old tiles and 1,289 in total. The reproducible finite check of that enumeration compares every position against the concrete table. Independent constructor and comparison: `H100-2.4/auditores/A/COMPROBAR_TABLA.py`, in the certified distribution.

**Lemma A5.** A new raster with zero top boundary and first row of binary value $v$ exists if and only if the interpreter starting at 213 with first word $v$ can reach 211. In the direct construction from an execution, one may impose $N>w$ and $v<2^{w-1}$.

**Proof.** Under a zero top boundary only seeds are admitted; call their indices $f_i\in\{0,1\}$. In the rest of the raster take the first site $w+K$ where a seed reappears, or $K=N-w$ if none reappears. In both cases east at $w+K-1$ and south at $K$ are zero: at a cut they are required by west and north of the new seed respectively, and at the end by the two raster boundaries. The index $K$ must be at least $w$, since initial seeds have positive south. Subtract 2 from each index in the $K$ sites after the first row. For $i<w$, their marked north $460+f_i$ can only originate from old north $f_i$: all old colors are $\le458$. For $w\le i<K$, south above is an old color $\le458$, so old north was not marked. The first west is zero because of the last seed of the first row. The final boundaries just proved and the other matches give an old raster of width $w$, length $K$ and top $f$. A4 gives acceptance. This proof permits later seeds and does not require $N$ to be a multiple of $w$.

Conversely, take the full-row construction of A4 through the first erasure, inclusive. After initialization, north at every site comes from a configuration row and is at least 3; the final erasure row feeds no later row. Applying $\mu$ therefore changes only the bit top boundary of the first row. Prepending the $w$ datum seeds restores all matches and preserves the two final boundaries. At least one row follows the seed. Each group's width may be increased arbitrarily before constructing the rows. This ensures $v<2^{w-1}$. For $v=(e+p)^2+e$, A1 and A2 identify acceptance with public output.

## A6. Calendar and block disjointness

In the following formulas $q=1289,\ M=461,\ D=2^{22}$. Write $s_n(R)=\sum_{i<n}R^i$. Let $K=\sum_{j<q}D^j$. The concrete system, projected onto its outer leaves, requires

$$
\begin{gathered}
R>D^{6q},\quad R>v,\quad W=Rt,\quad J=Wu,\qquad
G_w(R-1)=W-1,\quad G(R-1)=J-1,\\
I=v+(R-2)c,\qquad I+I_b=G_w,\qquad X+X_b=KG,\\
Y=X(C_0+RC_e+WC_s),\quad Y=K_tG+A,\quad
X=WQ+G_w+(D-1)I .
\end{gathered}
$$

Here all outer leaves, including the two differences $R-D^{6q},R-v$, are strictly positive. $Y$ and $H_o=K_o(G+J)$ are computed expressions. The Pell subsystem lemma, proved in the volume's arithmetic appendix, identifies existence of its inner leaves with $J$ being a power of two and $L\mathbin{\&}P=0$, where $L=G_w+J(X+JA)$, $P=2c+J(X_b+JH_o)$. The symbol $\&$ denotes bit intersection. Using the subsystem here precedes any assumption that $R$ is even. The equations and positivity give $J\ge W\ge R>4,\ J\le L$ and $P>0$, bounds read directly from the wires.

**Calendar.** A positive divisor of $2^j$ is a power of two: remove a factor of 2 while it is even, and if an odd number divides $2^j$, coprimality with 2 removes all $j$ factors, leaving a divisor of 1. From $R\mid W\mid J$ we obtain $R=2^r,W=2^a,J=2^b$. By the two geometric equations, $2^r-1$ divides $2^a-1$ and $2^b-1$. Writing $a=rk+h$, $0\le h<r$, the remainder of $2^a-1$ modulo $2^r-1$ is $2^h-1$, between 0 and $2^r-2$; only $h=0$ works. Likewise for $b$. Thus
$$
 W=R^w,\quad J=R^N,\quad 1\le w\le N,\quad G_w=s_w(R),\quad G=s_N(R).
$$
The final identities follow by multiplying the sums by $R-1$, telescoping and cancelling. Divisibility of $N$ by $w$ is neither derived nor required.

**Separation.** Since $K<R$, $KG\le(R-1)G=J-1$; $X,X_b<J$. Also $G_w<W\le J$, and $2c\le(R-2)c<I<G_w$. The two lower levels in each Horner expression fit in a binary block of size $J$; multiplying by $J$ shifts exactly one block. By uniqueness of binary representation, $L\mathbin{\&}P=0$ is equivalent simultaneously to
$$
 G_w\mathbin{\&}(2c)=0,\quad X\mathbin{\&}X_b=0,\quad A\mathbin{\&}H_o=0.
$$
The final block may have arbitrary length. In general, $s+t=u,\ s,t\ge0$ and $s\mathbin{\&}t=0$ imply that every bit of $s$ belongs to $u$, since the sum has no carry; conversely, if the bits of $s$ belong to $u$, removing them gives $u-s$ disjoint from $s$. Thus the digits of $X$ at each of the $N$ base-$R$ sites are $\sum_{j\in S_i}D^j$ for subsets $S_i\subseteq\{0,\ldots,q-1\}$. Since $R,D$ are powers of two and $K<R$, those binary positions are separated without overlap.

## A7. What the single color product checks

Let $o_j,a_j,n_j,s_j$ be the sides of tile $j$, all between 0 and $M$. For $k=0,1,2$, let $h_k=(2k+1)q-1$ and $d_k=D^{h_k}$. Constants are defined before receiving $e,p$:

$$
\begin{aligned}
C_0&=\sum_{j<q}\bigl(D^{h_0-j}+(M-o_j)D^{h_1-j}+(M-n_j)D^{h_2-j}\bigr),\\
C_e&=\sum_{j<q}a_jD^{h_1-j},\qquad C_s=\sum_{j<q}s_jD^{h_2-j},\\
K_o&=(D-1)(d_0+d_1+d_2),\qquad K_t=d_0+M d_1+M d_2 .
\end{aligned}
$$

Multiplication by $R$ shifts one site, and by $W$ shifts $w$ sites. In $Y=X(C_0+RC_e+WC_s)$, the contribution in band $k$ from a selected index $l$ and table term $j$ has exponent $h_k+l-j$ of $D$. The three exponent intervals lie in $[0,2q-2]$, $[2q,4q-2]$ and $[4q,6q-2]$. For a fixed exponent and $l$, there is only one $j$. At a site, the first band receives coefficients at most $q$; the second, at most $2qM$ from current and preceding selections; the third, at most $2qM$ from current and upper selections. Since $2\cdot1289\cdot461<2^{22}$, all bands have exact coefficients without carry. The complete local polynomial has value below $D^{6q-1}<R$; there is no carry between sites either. This estimate covers sites after $N$ that may receive a shifted summand; the mask observes only through site $N$.

The mask $H_o=K_os_{N+1}(R)$ retains the 22 bits of each of the three central digits $h_0,h_1,h_2$ at sites $0,\ldots,N$. The target $K_tG$ has digits $1,M,M$ there for $i<N$, and three zeros for $i=N$. Its bits lie in the mask. Conditions $Y=K_tG+A$ and $A\mathbin{\&}H_o=0$ are equivalent to $Y\mathbin{\&}H_o=K_tG$, considering $A\ge0$ for now. In the forward direction the summands are disjoint; in the reverse direction, removing observed bits from $Y$ gives $A$, disjoint from the mask.

The center of each band requires $l=j$. For $i<N$, the first center counts $|S_i|$, selecting exactly one tile $j_i$. The second imposes $M-o_{j_i}+a_{j_{i-1}}=M$, with zero preceding contribution if $i=0$. The third imposes $M-n_{j_i}+s_{j_{i-w}}=M$, with zero upper contribution if $i<w$. For $i=N$ the current selection is empty: the second and third centers require precisely $a_{j_{N-1}}=0,\ s_{j_{N-w}}=0$. These are all the rules of the new raster in A4 and A5. Conversely, from a raster take $X=\sum_{i<N}D^{j_i}R^i$. The same coefficients in reverse give allowed selection and correct projection. Nothing in this proof imposes new restrictions on digits outside the mask.

## A8. Recovering the input and avoiding the spurious witness

We obtained $X=\sum_{i<N}D^{j_i}R^i$. By A5 the first $w$ indices are bits $f_i=j_i$, so $D^{j_i}=1+(D-1)f_i$. Writing $F=\sum_{i<w}f_iR^i$, reduction of $X$ modulo $W$ gives $G_w+(D-1)F$. The final outer equation gives $G_w+(D-1)I$ for the same remainder. We have $0\le F,I\le G_w$ from their digits and $I+I_b=G_w$. Both remainders are at most $DG_w\le(R-1)G_w=W-1$, since $D<R$. Uniqueness of the remainder and $D-1>0$ give $I=F$. The old reduction imposed only the sum $I+I_b$ on those wires; the new equality fixes $I$ from the selector itself.

Transport now identifies the binary value. Set $b=2c$. Since $b<W$, it has $w$ base-$R$ digits, all even by $b\mathbin{\&}G_w=0$. Write them as $2c_i$, with $0\le c_i<R/2$. Dividing by two gives $c=\sum c_iR^i$. The outer equation is equivalent to $v+Rc=I+2c$. On the left the digits are $v,c_0,\ldots,c_{w-1}$, since $v<R$. On the right they are $f_i+2c_i\le R-1$, with zero digit at position $w$. By uniqueness,
$$
v=f_0+2c_0,\qquad c_{i-1}=f_i+2c_i\ (1\le i<w),\qquad c_{w-1}=0 .
$$
Successive substitution gives $v=\sum_{i<w}2^if_i$. Conversely, for any bits of $v<2^w$, taking $c_i=\lfloor v/2^{i+1}\rfloor$ satisfies the recurrence. With $v<R$ this gives $c_i<R/2$, so $2c$ has even digits without carry and all transport conditions hold.

## A9. Both implications and strict margins

Given the circuit's 45 positive witnesses, read its outer equations and apply the subsystem lemma. A6–A8 recover a raster with initial word $v=(e+p)^2+e$. A5, A2 and A1 produce an output of $p$ by program $e$. All these steps apply to one common assignment.

Conversely, take the finite prefix through the output and the rows of A1–A5. If $B$ is a maximum of the numbers in any of the 40 registers during the prologue and that finite simulation, choose for each a word of positive length $u$ with $2^{u-1}>\max(B,v)$. This gives $w=40u,\ N>w,\ v<2^{w-1}$. Choose a power of two $R>\max(v,D^{6q},K_t,4)$. Set $W=R^w,J=R^N,G_w=s_w(R),G=s_N(R),t=R^{w-1},u'=R^{N-w}$. The radius and code margins are positive by construction. The $I$ of A8 is positive since $v>1$; its complement $I_b=G_w-I$ is positive because of the free high bit. Transport $c$ is positive since $c_0=\lfloor v/2\rfloor>0$. There is one tile selected per site and $q>1$ possibilities, so $0<X<KG$ and $X_b=KG-X>0$. The quotient $Q=\sum_{i=w}^{N-1}D^{j_i}R^{i-w}$ is positive since $N>w$.

The color margin remains. We have $C_s>0$, since the table includes a seed with south 460; $X\ge R^{N-1}$ and $WC_s\ge R$. Thus $Y\ge R^N=J$. Since $K_t<R$, $K_tG\le J-1$. Hence $A=Y-K_tG>0$ and is disjoint from $H_o$ by A7. A6 combines the three pairs into one pair of disjoint integers. The constructive direction of the Pell lemma supplies the remaining positive leaves, including free coordinates that may be chosen as 1. The interpretation of the 28 comparisons and the same DAG is given in the equation and operation chapters. Raster reconstruction, divisions, powers and bounds in this proof explain the witnesses' existence and meaning; the computation counted is evaluation of the 100 circuit nodes on those already supplied witnesses.

## A10. Hypotheses used when composing the lemmas — v0.2 clarification

This section expands two connections in the preceding exposition; it does not change the tile rules.

**The first cut after the seed.** If a seed reappears at site $w+K$ with $K<w$, its zero north would have to match the positive south of the initial seed at $K$. This is impossible. If none reappears and $K=N-w<w$ is taken, the final zero-south condition at $N-w$ likewise contradicts that initial positive south. Thus in both cases $K\ge w$. The cut supplies exactly the two boundaries used in A4: east zero at $w+K-1$ and south zero at $K$. After removing the seed row, these indices are endpoints $K-1$ and $K-w$ of the old prefix. No step assumes divisibility of $K$ or $N$ by $w$.

**Application of the Pell system.** The outer equalities and positivity give $J\ge W\ge R>\Theta>4$. The expression $L=G_w+J(X+JA)$ implies $L>J$, and $P=2c+J(X_b+JH_o)>0$. In particular $a=L-1\ge2$, $1<J\le a+1$, and the hypotheses of Supplement S2 hold. The reading direction of S2 does not need parity of $P$: it first obtains that $J$ is a power of two. Only afterward are $R,W$ deduced to be even, $G_w$ odd and $P$ even, identifying disjointness of $L-1$ and $L$. In the constructive direction the powers of two are chosen before constructing the S2 witnesses, so its parity hypothesis is already justified.

**Binary separation.** Inequalities $G_w,2c,X,X_b<J$ must be established before interpreting block disjointness. If $J=2^j$, those four numbers occupy only positions $<j$; multiplying by $J$ shifts them exactly $j$ bits. The upper block needs no length bound because no further block starts beyond it. Support equality and the three disjointness conditions are then equivalent by uniqueness of binary expansion. Bit access is not used as a hidden verifier operation.
