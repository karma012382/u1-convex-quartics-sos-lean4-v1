# Sums of squares for convex quartics with circle symmetry

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

Version 1.0.0 | 29 December 2026

## Abstract

A convex quartic on complex space has a canonical quadratic form on Hermitian matrices if it is invariant under a common change of phase. We prove a real sum of squares theorem in every finite dimension when this form has at most two negative eigenvalues. A fixed point selects a section of the positive cone on which one linear functional controls both negative directions. Every convex circle-invariant quartic in complex dimension at most four is a real sum of squares. In complex dimension five we allow three negative eigenvalues and obtain squares of Hermitian quadratics. The key estimate measures how a commutator limits the simultaneous concentration of three matrix directions. We also give symmetry criteria, bounds for scalar Gram corrections and explicit tests of the dual cone. A symmetric state of Schmidt number three illustrates why a rank condition alone cannot separate a convex form from sums of squares.

## Two cones and one bilinear form

The question is sensitive to what may be squared. Blekherman [1] established the existence of convex forms outside the SOS cone. El Khadir [2] proved the SOS conclusion for real quaternary quartics, and Mao and Wang [3] proved it for ternary sextics. The stronger requirement of a polynomial Gram factorization of the Hessian is studied by Ahmadi and Parrilo [4]. Here convexity always means convexity on the underlying real vector space.

**Definition 1.** Write $`V=\mathrm{Herm}_m`$ with inner product $`\mathrm{tr}(XY)`$, $`P_z=zz^*`$ and $`z^2=z\otimes z`$. Let $`S`$ project onto the symmetric tensors. Common phase invariance leaves only bidegree $`(2,2)`$. Comparing monomials gives a unique $`W=SWS=W^*`$ and a self-adjoint real operator $`F`$ on $`V`$ such that

```math
f(z)=\langle z^2,Wz^2\rangle,\qquad B(X,Y)=\mathrm{tr}(W(X\otimes Y))=\langle X,FY\rangle,\qquad \Phi(X)=B(X,X).
```

Thus $`f(z)=\Phi(P_z)`$. We count negative eigenvalues of $`F`$ with multiplicity and denote their number by $`n_-`$. We call $`F`$ balanced at scale $`r`$ if $`F(I)=rI`$. The norm on $`V`$ is Hilbert-Schmidt unless marked otherwise.

**Definition 2.** A Hermitian SOS is a sum of squares of $`q_X(z)=z^*Xz`$ with $`X\in V`$. A real SOS allows all real quadratic forms in the real and imaginary coordinates. Both cones are closed. Indeed a basis of the allowed quadratics has a positive definite second moment matrix on the sphere by linear independence. Integration therefore bounds the traces of positive semidefinite Gram matrices along any convergent sequence. Take a convergent subsequence of the matrices.

A real quadratic is $`q_X+\mathrm{Re}\,h`$ for a holomorphic quadratic $`h`$. Averaging its square over phase gives $`q_X^2+|h|^2/2`$. Consequently the dual of the real SOS cone on this invariant space consists of $`\rho=S\rho S`$ with $`\rho\succeq0`$ and $`\rho^\Gamma\succeq0`$, where $`\Gamma`$ transposes the second tensor factor. Indeed the two kinds of square test $`\rho^\Gamma`$ on vectorized Hermitian matrices and $`\rho`$ on symmetric vectors. The first test extends to all matrices by writing them as $`A+iB`$ with Hermitian parts, since swap symmetry cancels the imaginary cross term. We call these dual matrices symmetric PPT matrices. We use the trace pairing throughout.

**Lemma 1.** For a convex $`f`$, the map $`F`$ preserves the positive semidefinite cone. For positive semidefinite $`U,V'`$ of positive ranks $`a,b`$,

```math
0\le B(U,V')\le K_{ab}\sqrt{\Phi(U)\Phi(V')},\qquad K_{ab}=3\sqrt{\frac{ab}{(a+1)(b+1)}}.
```

**Proof 1.** The Hessian divided by four is $`2B(P_x,P_y)+\mathrm{Re}\langle x^2,Wy^2\rangle`$. Vary the phase of $`y`$ to obtain positivity. Averaging $`f(sx+ty)`$ over independent phases gives $`s^4f(x)+4s^2t^2B(P_x,P_y)+t^4f(y)`$. Its second derivative along $`(s,-t)`$ is $`12s^4f(x)+12t^4f(y)-16s^2t^2B(P_x,P_y)`$. Minimizing over the ratio gives the factor $`3/2`$ for rank one, including zero values by continuity. Take $`x=\sqrt U u`$ with $`u`$ uniform on the complex unit sphere of the support, and sample $`y`$ independently in the same way. Then $`\mathbb E P_x=U/a`$ and $`\mathbb E f(x)=2\Phi(U)/(a(a+1))`$. Phase averaging pairs the indices, and rotation of two coordinates gives a fourth moment twice the mixed second moment. Their sum in $`\mathbb E\|u\|^4=1`$ fixes the denominator. Cauchy-Schwarz now gives the claim.

## A common positive direction

**Theorem 1.** In every finite complex dimension, if $`f`$ is convex and $`n_-\le2`$, then $`f`$ is a real SOS.

**Proof 2.** Add $`\epsilon\|z\|^4`$ for now. Its canonical form is $`((\mathrm{tr}X)^2+\mathrm{tr}(X^2))/2`$, so the index cannot increase. The perturbed $`B`$ is strictly positive on nonzero positive semidefinite pairs. We first locate the section on which a simultaneous decomposition can be chosen.

Put $`K=3m/(m+1)`$ and $`\kappa=(K-1)/(K+1)`$. Lemma 1 and the arithmetic-geometric mean inequality imply

```math
\Phi(U-V')\ge-\kappa\Phi(U+V')\quad (U,V'\succeq0).
```

Suppose a finite distribution on $`X_i\succeq0`$ has probabilities $`p_i`$, mean $`A`$ and constant $`B(X_i,A)=c`$. With columns $`\sqrt{p_i}X_i`$ in $`Z`$, the matrix $`J=Z^TFZ`$ has eigenvector $`s=(\sqrt{p_i})`$ of eigenvalue $`c`$. Every eigenvalue is at least $`-\kappa c`$. To see this split $`\sum p_i t_i X_i`$ into positive and negative coefficient parts. The value of $`\Phi`$ on their sum is at most $`c\sum p_i t_i^2`$ by $`2|t_i t_j|\le t_i^2+t_j^2`$. Apply the displayed inequality.

For trace-one $`R\succeq0`$ take the section $`D_R=\{X\succeq0:B(R,X)=1\}`$ and the convex hull $`\mathcal M_R`$ of $`(X,XX^T)`$ on it. Here $`X`$ in an outer product is a real coordinate column in $`V`$. These compact sets vary continuously since $`Y\mapsto Y/B(R,Y)`$ parametrizes the section from the trace-one base with denominator uniformly bounded below. For the convex hull use at most one more point than the ambient dimension by affine dependence.

Write $`C=M-AA^T`$ for the covariance at $`(A,M)\in\mathcal M_R`$. For $`H\succeq0`$ with $`F+H\succeq0`$ put

```math
L_H=\mathrm{tr}(HM)-A^T(F+H)A,\qquad
g=\inf_H L_H=\nu_-(C^{1/2}FC^{1/2})-\Phi(A),
```

where $`\nu_-`$ sums absolute negative eigenvalues. Indeed $`L_H=\mathrm{tr}(HC)-\Phi(A)`$. The negative spectral subspace gives the trace lower bound, attained for invertible $`C`$ by choosing $`C^{1/2}HC^{1/2}`$ equal to the negative part. The optimizer for $`C+\eta I`$ costs no more on $`C`$, giving the singular case by a limit. Thus $`g`$ is continuous and concave.

Map $`R`$ to all $`A/\mathrm{tr}A`$ from maximizers of $`g`$ on $`\mathcal M_R`$. The values are nonempty and compact. They are convex since a mixture after normalization can be formed before normalization by weighting inversely by the traces. The graph is closed by continuity of the sets and objective. Kakutani's fixed point theorem supplies $`R`$ and a maximizing distribution with $`A=cR`$, $`c=\mathrm{tr}A>0`$. Hence $`B(X_i,A)=c=\Phi(A)`$. For $`\Pi=I-ss^T`$ we have $`C=Z\Pi Z^T`$. A singular value decomposition of $`Z\Pi`$ identifies the nonzero spectra of $`C^{1/2}FC^{1/2}`$ and $`\Pi J\Pi`$. Only the positive eigenvector $`s`$ is removed. Congruence bounds the negative index by two, so on this whole section

```math
\max g\le(2\kappa-1)c=-3c/(4m+1).
```

Choose $`\tau`$ equal to half the absolute value of this last bound. Finitely many open sets $`L_{H_i}<-\tau`$ cover the moment set. The downward closure of the image $`(L_{H_i}+\tau)_i`$ is closed by compactness and convex by concavity. It excludes zero. Strict separation from zero gives a nonnegative normal, which we scale to sum one. Mixing the $`H_i`$ with these weights gives a single $`H`$ with $`\max L_H<-\tau`$.

To recover the rank put $`S_0=F+2H`$. On its support $`T=S_0^{-1/2}FS_0^{-1/2}`$ lies between $`-I`$ and $`I`$. Set $`H'=S_0^{1/2}(-T)_+S_0^{1/2}`$, zero on the common kernel. Then $`H'\preceq H`$ by $`(-t)_+\le(1-t)/2`$, $`P=F+H'\succeq0`$ and $`\mathrm{rank}\,H'\le2`$. Covariance positivity preserves the bound on $`L`$. At a maximizer $`(A_0,M_0)`$ of $`L_{H'}`$ let its value be $`\ell`$ and $`a_0=A_0^TPA_0>0`$. Differentiate towards $`(X,XX^T)`$ to get

```math
X^TH'X-2A_0^TPX+a_0\le\ell,\qquad d(X)=A_0^TPX/\sqrt{a_0}.
```

Thus $`d>0`$ on the section, $`P-d^Td\succeq0`$ and $`d(X)^2-X^TH'X\ge(d(X)-\sqrt{a_0})^2-\ell>0`$. Scale to the entire nonzero positive cone.

Factor $`H'=h_1^Th_1+h_2^Th_2`$, allowing zero rows. Write $`d(P_z)=z^*Dz`$ and $`(h_1+ih_2)(P_z)=z^*Nz`$. The inequality $`|z^*Nz|\le z^*Dz`$ gives a positive block matrix with diagonal blocks $`D+Y,D-Y`$ and upper block $`N`$ for some Hermitian $`Y`$. Here is the numerical radius argument. Normalize $`D`$ to $`I`$ by congruence. If infeasible, the affine space has positive distance from the positive cone since an approximating sequence would bound $`Y`$ by both diagonal blocks. A strict separating positive matrix must have equal diagonal blocks $`L`$ and off-diagonal $`Q=L^{1/2}KL^{1/2}`$ with $`K`$ a contraction by the Schur complement on the support. By singular value decomposition $`K`$ is a convex combination of unitaries. Expanding each in an eigenbasis $`u_j`$ gives $`|\mathrm{tr}(Q^*N)|\le\sum_j\|L^{1/2}u_j\|^2=\mathrm{tr}L`$, precluding strict separation.

Let $`a,b`$ be the images of $`z`$ under the two block Gram factors. Then $`a^*b=z^*Nz`$ and $`2d(P_z)=\|a\|^2+\|b\|^2`$. Lagrange's identity gives

```math
f(z)=P_z^T(P-d^Td)P_z+\tfrac14(\|a\|^2-\|b\|^2)^2+\sum_{i<j}|a_i b_j-a_j b_i|^2.
```

The last squares split into real and imaginary parts. Closedness permits $`\epsilon\downarrow0`$.

**Why the axis moves.** For $`F(I)=I`$ and a traceless unit $`N`$, the radial comparison measures $`\|N\|_{\rm op}^2[-\Phi(N)]_+`$. Appendix A bounds it by $`333/2000<1/6`$ through dimension six. In dimension three take $`P=|z_1|^2`$, $`Q=|z_2|^2+|z_3|^2`$, $`x=203/500`$, $`a=1-2x`$, $`b=2(1-x)/3`$. The form $`aP^2+4xPQ+bQ^2`$ is convex since $`36ab-16x^2=668/15625>0`$. After rescaling the norms the mixed coefficient lies between zero and six, whose endpoint forms are convex and increasing in both nonnegative arguments. Its diagonal matrix has rows $`(a,x,x),(x,b,b/2),(x,b/2,b)`$, with eigenvalue $`1-3x`$ on $`(2,-1,-1)`$. The off-diagonal modes are positive. Padding by separate fourth powers preserves the cost $`109/750>1/7`$. For two such blocks and a singleton, let $`R_i`$ denote the squared block norms. The square of $`(2R_1+2R_2+R_3)/5`$ fits inside $`R_1^2/3+R_2^2/3+R_3^2`$ by Cauchy-Schwarz, and its diagonal coefficients $`4/25`$ cover both costs. Theorem 1 chooses an axis without assuming any block structure.

## Three negative directions in dimension five

**Theorem 2.** If $`m=5`$, $`f`$ is convex and $`n_-\le3`$, then $`f`$ is a Hermitian SOS.

**Proof 3.** Suppose a separating functional satisfies $`\ell(f)<0`$ and $`\ell(q_X^2)\ge0`$. Set $`\langle Y,GX\rangle=\ell(q_Xq_Y)`$. Then $`G\succeq0`$ on $`V`$ and $`\mathrm{Tr}(FG)<0`$, where the capital trace is on operators. Every real Gram decomposition has the second representation

```math
G(X)=\sum_k\langle K_k,X\rangle K_k=\sum_k K_k X K_k.
```

Indeed applying $`\ell`$ to $`P_zXP_z=q_X(z)P_z`$ contracts precisely the same second moments. This makes $`G`$ positive as a map on matrices. Perturb $`f`$ as before and add a small positive sphere average to $`\ell`$. Strict separation survives and both maps send nonzero positive inputs to positive definite outputs.

Brouwer's theorem applied to $`GF`$ normalized by trace on the trace-one base gives $`A>0`$, $`D=F(A)>0`$ and $`G(D)=rA`$. Rescale $`G`$ to make $`r=1`$. Take $`C>0`$ with $`C^2=D^{-1/2}(D^{1/2}AD^{1/2})^{1/2}D^{-1/2}`$ and $`L(X)=CXC`$. Replace $`F,G`$ by $`LFL,L^{-1}GL^{-1}`$. These are inverse changes of coordinates on form and dual, preserving the pairing, inertia and both representations. They fix $`E=L^{-1}A=LD`$. Each preserves $`[-E,E]`$, so iteration on a scaled eigenvector bounds every eigenvalue in modulus by one. In particular $`0\preceq G\preceq I_V`$.

For $`J=G^{1/2}FG^{1/2}`$ the eigenvalue on $`E`$ is one. Its negative trace forces $`\nu=\nu_-(J)>1`$. Choose orthonormal negative eigenvectors $`v_i`$ and set $`H_i=G^{1/2}v_i`$, padding with zeros up to three. Completing the basis includes the nonzero $`H_i`$ among the $`K_k`$. Define

```math
U=\sum_i H_i^2,\quad d=\mathrm{tr}\,U\le3,\quad u=\mathrm{tr}(U^2)\ge d^2/m,\quad \nu=-\sum_i\Phi(H_i).
```

For $`t`$ uniform on the real unit two-sphere put $`H=\sum t_i H_i`$. Then $`\mathrm{tr}(H^2)\le1`$ and its mean is $`d/3`$. The fourth moment tensor equals the sum over three pairings divided by 15, by rotation and $`\mathbb E t_1^4=1/5`$. Expanding gives

```math
15\mathbb E\,\mathrm{tr}(H^4)=3u-\tfrac12\sum_{i,j}\|[H_i,H_j]\|^2.
```

Extend the second index to all Gram factors. Expanding the commutators and using both representations of $`G`$ gives

```math
\tfrac12\sum_{i,j}\|[H_i,H_j]\|^2\le\mathrm{tr}(G(I)U)-\sum_i\langle H_i,GH_i\rangle
\le (d+\sqrt{mu})/2-d^2/3.
```

The last step uses $`\|G-I_V/2\|\le1/2`$ and $`\langle v_i,G^2v_i\rangle\ge\langle v_i,Gv_i\rangle^2`$. For $`d\ge m/12`$, $`3u-\sqrt{mu}/2`$ increases from $`u=d^2/m`$. For smaller $`d`$ the following right side is negative in dimensions five through seven. Hence

```math
15\mathbb E\,\mathrm{tr}(H^4)\ge(3/m+1/3)d^2-d.
```

The role of this estimate can be seen before any subdivision. For a unit matrix direction, split the positive and negative eigenvalues into supports of sizes $`a,b`$. Lemma 1 and the contraction bound on $`\Phi(|H|)`$ limit the negative depth to $`\kappa_{ab}=(K_{ab}-1)/(K_{ab}+1)`$. In dimension four the worst split is $`(2,2)`$ and $`3\kappa_{22}=1`$. In dimension five the split $`(2,3)`$ already exceeds that threshold. A unit direction distributing half its squared norm uniformly on each of the two sign blocks has fourth trace $`2(1/4)^2+3(1/6)^2=5/24`$. Yet at $`d=3`$ the spherical mean must be at least $`9/(5m)=9/25`$. When $`u`$ is minimal at that endpoint the commutators must vanish. Increasing $`u`$ only raises the lower bound. A price for the fourth moment can therefore replace three separate worst-case estimates.

Appendix A proves $`-\Phi(H)+\beta_m\mathrm{tr}(H^4)\le c_m`$ for unit $`H`$. Scaling down bounds $`-\Phi(H)`$ by $`c_m\mathrm{tr}(H^2)-\beta_m\mathrm{tr}(H^4)`$. Averaging yields

```math
\nu\le R_m(d)=c_m d-\frac{\beta_m}{5}\big((3/m+1/3)d^2-d\big).
```

For $`m=5`$ the pair $`(c_m,\beta_m)=(423/1000,1/4)`$ gives an increasing quadratic on $`[0,3]`$ with $`R_5(3)=999/1000`$. This contradicts separation.

For dimensions six and seven the corresponding pairs are $`(436/1000,7/25)`$ and $`(447/1000,57/200)`$. The increasing bounds end at $`132/125`$ and $`981/875`$. A separator would require respectively $`d>2749/1000`$ and $`d>2540/1000`$ after perturbation and simultaneous normalization.

## Independent symmetry criteria

**Theorem 3.** For $`m=5,6,7`$ a convex quartic invariant under the irreducible action of $`U(2)`$ on $`\mathrm{Sym}^{m-1}\mathbb C^2`$ is a real SOS, without an inertia restriction.

**Proof 4.** Put $`p=m-1`$. In the monomial basis $`e_i=X^{p-i}Y^i`$ the squared norms are $`1/\binom pi`$. The raising and lowering operators are $`E_+e_i=i e_{i-1}`$ and $`E_-e_i=(p-i)e_{i+1}`$, and the weight operator $`D`$ has entries $`p-2i`$. Use the sum action on tensor products. For $`0\le k\le p`$ the highest vector $`(X_1Y_2-Y_1X_2)^k(X_1X_2)^{p-k}`$ has weight $`r=2p-2k`$ and swap sign $`(-1)^k`$. The identity $`E_+E_-^j v=j(r-j+1)E_-^{j-1}v`$ gives chains of length $`r+1`$. The Casimir $`D^2+2(E_+E_-+E_-E_+)`$ separates the chains by $`r(r+2)`$, and their dimensions sum to $`m^2`$.

Write $`P_k`$ for the spectral projections. Averaging a separator over the group leaves $`W=\sum w_kP_k`$ and $`\rho=\sum v_kP_k`$ with even indices. Positivity requires $`v_k\ge0`$. For the conjugation action the highest vectors $`E_+^l`$ give one chain each of dimensions $`2l+1`$, $`0\le l\le p`$. Testing the partial transpose on these vectors therefore amounts to

```math
\sum_k v_k\,\mathrm{tr}\big(P_k(E_+^l\otimes E_-^l)\big)\ge0.
```

This follows by vectorization as in Definition 2. In pairing coordinates multiply $`v_k`$ by $`\mathrm{rank}\,P_k`$. Appendix A verifies that every ray of this cone pairs nonnegatively with every ray defined by the selected necessary Hessian tests. A negative pairing is impossible.

**Theorem 4.** Let $`x\in\mathbb C^2`$, $`y\in\mathbb C^3`$, $`P=\|x\|^2`$, $`R=\|y\|^2`$. Suppose

```math
f=P^2+R^2+T(x,y)+\mathrm{Re}\,Q(x,\bar y),
```

where $`T`$ is real of bidegree $`(1,1)`$ in each block and $`Q`$ is quadratic in each displayed argument. Convexity implies real SOS. The same holds with positive semidefinite Hermitian quadratics in place of $`P,R`$.

**Proof 5.** Vary the relative phase. Testing at an axis and then at unit pairs in directions $`(x,-y)`$ and $`(ix,-iy)`$ gives, after rescaling,

```math
T\ge |Q|,\qquad T+|Q|\le6PR,\qquad 3|Q|\le2PR+T.
```

The last coefficient comes from $`(1+it)^4`$. Lift $`x\bar y^T`$ to an arbitrary matrix $`V`$. In $`\widehat T`$ replace $`x_i\bar x_k y_j\bar y_l`$ by $`V_{il}\bar V_{kj}`$. In $`\widehat Q`$ use $`V_{ij}V_{kl}`$ with separately symmetrized coefficients. Let $`D(V)=\sum_{a,i}T(e_a,\overline{V_{i,:}})`$. Take independent entries of $`g\in\mathbb C^2`$ equal to zero with probability one half and otherwise uniform on $`\sqrt2`$ times the fourth roots of unity. The moment $`\mathbb E g_i g_j\bar g_k\bar g_l=\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}`$ gives

```math
\mathbb E(PR,T,Q)(g,V^*g)=(3\|V\|^2,D(V)+\widehat T(V),2\widehat Q(V)).
```

The third inequality makes $`6\|V\|^2+D+\widehat T+6\mathrm{Re}\,\widehat Q`$ a nonnegative real quadratic. Diagonalize and substitute $`V=x\bar y^T`$. With $`T_\perp=T((-\bar x_2,\bar x_1),y)`$ the result is an SOS $`A=6PR+2T+T_\perp+6\mathrm{Re}\,Q`$. The external positive map decomposition theorem of Størmer and Woronowicz [5,6] gives a positive matrix plus a partial transpose of a positive matrix for each nonnegative bi-Hermitian form in size $`2`$ by $`3`$. On product vectors both pieces give real squares. Apply it to $`T`$ and $`6PR-T_\perp`$. Now

```math
6f=A+(6PR-T_\perp)+4T+6(P-R)^2.
```

Positive definite pure quadratics reduce by invertible changes of variables. In the semidefinite case the three inequalities follow by scaling on the positive locus and continuity, or directly by taking the limiting length ratio at a zero. Adding $`\epsilon I`$ to each pure quadratic preserves the inequalities. Apply the algebraic argument and pass to the closed cone.

## How much scalar correction is needed?

**Theorem 5.** In dimension five, a positive definite convex circle-invariant quartic admits determinant-one complex coordinates balanced at some scale $`r>0`$. In these coordinates $`f+(11r/125)\|z\|^4`$ is a Hermitian SOS. A form with a nonzero zero is already a real SOS.

**Proof 6.** Minimize the standard complex Gaussian mean of $`f(gz)`$ over $`\det g=1`$. A positive lower bound on the unit sphere gives coercivity. The mean is twice $`\Phi(gg^*)`$, so at a minimum traceless Hermitian variations give $`F(I)=rI`$ in the new coordinates. Diagonalize $`Y`$ and split it as in Theorem 2. The matrix $`b_{ij}=B(P_{e_i},P_{e_j})`$ is nonnegative with row sum $`r`$, hence $`\Phi(|Y|)\le r\|Y\|^2`$. For opposite supports $`K_{ab}\le3/\sqrt2<17/8`$. Restoring the exact scalar eigenvalue after the traceless estimate gives

```math
\Phi(Y)+(9r/25)\|Y\|^2-(34r/125)(\mathrm{tr}Y)^2\ge0.
```

Substitute $`P_z`$. In dimension four the same argument gives $`\kappa\le1/3`$, which cancels the shift exactly. At a zero the whole complex line vanishes. Convexity makes $`f`$ constant along it, since $`f(x+v)\le(1-t)f(x/(1-t))+tf(v/t)`$ for a vector $`v`$ on the line. Let $`t`$ tend to zero and reverse the translation. Pass to the quotient, padding smaller dimensions by separate fourth powers and using closure if needed.

**Corollary 1.** Every convex circle-invariant quartic in complex dimension at most four is a real sum of squares. In dimension four the scalar correction vanishes in the proof of Theorem 5. For fewer variables, extend the form by ignoring the additional coordinates and restrict the resulting squares.

**Lemma 2.** For real blocks of dimensions at least two and $`0\le l\le u`$, every biquadratic $`H`$ with $`lPR\le H\le uPR`$ gives a convex $`P^2+R^2+H`$ precisely when $`u\le6`$ and $`u\le2+2l`$.

**Proof 7.** Write $`H=lPR+(u-l)K`$ with $`0\le K\le PR`$. Restrict the first argument to the plane of $`x,a`$. A nonnegative real biquadratic on two by any number of coordinates is a sum of bilinear squares. Indeed its dual SOS moment blocks are $`A,B,B,C`$ with symmetric $`B`$ and positive block matrix. Regularize and normalize to $`A=I`$, diagonal $`B`$. The diagonal pairs with lower block $`B^2`$ are sums of product moments and $`C-B^2\succeq0`$ supplies the rest. Closedness and duality prove the assertion.

Write $`K=\|L\|^2`$ there. For direction $`(a,-b)`$ put $`\alpha=\|x\|\|a\|`$, $`\beta=\|y\|\|b\|`$, $`p=x\cdot a`$, $`q=y\cdot b`$. The contribution of $`K`$ to the second derivative divided by four is $`\|L(a,y)-L(x,b)\|^2/2-\langle L(x,y),L(a,b)\rangle\ge-\alpha\beta`$. The pure contribution is $`\alpha^2+\beta^2+2p^2+2q^2`$. After division by $`\alpha\beta>0`$ this is at least $`2+4|XY|`$ for $`X=p/\alpha`$, $`Y=q/\beta`$. Keeping the lengths instead gives the bound

```math
(2+2l-u)\alpha\beta+2p^2+2q^2-2lpq.
```

The last three terms are nonnegative for $`l\le2`$ and at least $`-(2l-4)\alpha\beta`$ otherwise. This includes zero lengths. For necessity use $`H=uPR`$ along opposite radial directions and $`K=(x_1y_1-x_2y_2)^2`$ at $`(e_1,e_1)`$ along $`(e_2,e_2)`$.

**Theorem 6.** In the balanced coordinates of the $`2+3`$ family $`P^2+s^2R^2+csPR+s\mathrm{Re}\,Q`$, $`s>0`$, the maximum over convex members of the least scalar correction ratio $`\tau/r`$ is $`(19-2\sqrt{89})/9`$. Here $`\tau`$ is the least $`t`$ making both of the following forms positive semidefinite for some real $`\alpha,\delta,\eta`$, with $`X`$ complex symmetric and $`Y`$ Hermitian.

```math
\begin{aligned}
G_X&=\alpha W[X]+(t+\delta)\|X\|^2,\\
G_Y&=(1-\alpha)\Phi(Y)-\delta\|Y\|^2+\eta((\mathrm{tr}Y)^2-\|Y\|^2).
\end{aligned}
```

Here $`W[X]`$ evaluates $`W`$ on the vectorization of $`X`$. The sum evaluated at $`zz^T,P_z`$ is $`f+t\|z\|^4`$.

**Proof 8.** Put $`d=\max_{P=R=1}|Q|`$. Rescale $`y`$ by $`\sqrt s`$. The tests in Theorem 4 and Lemma 2 with $`l=c-d,u=c+d`$ give exactly $`c\ge d`$, $`c+d\le6`$, $`3d\le2+c`$. Write $`w=cs/4`$. Balance gives $`r=3/2+3w=2s^2+2w=6s^2-3`$, $`c=8s-6/s`$.

On the two traceless diagonal blocks the eigenvalues of $`F`$ are $`1/2,s^2/2`$. On $`\mathrm{diag}(3,3,-2,-2,-2)`$ the eigenvalue is $`b_0=r-5w`$. The off-diagonal block has value $`2w\|V\|^2+s\mathrm{Re}\,\widehat Q(V)`$ on a matrix of squared norm $`2\|V\|^2`$. The moment calculation of Theorem 4 gives $`2|\widehat Q(V)|\le3d\|V\|^2`$. Thus its quotient is at least $`s(c-3d)/4\ge-r/4`$. Indeed for $`c\le1`$ use $`s\le1`$ and $`r/s\ge2c`$, and for $`c\ge1`$ use $`r/s=6s-3/s\ge2`$ and $`3d\le2+c`$. At $`\alpha=0`$ take $`\delta=-t,\eta=b+t`$ where $`b`$ is the least traceless quotient. This gives $`\tau\le\max(0,2s^2-3)`$.

At $`\alpha=1`$ use $`G_Y=0`$. The mixed symmetric tensor block has eigenvalue $`cs/2`$. On the pure blocks Takagi decomposition bounds the coupling by $`\sqrt6\,sd/2`$ since the two nuclear norms of unit matrices are at most $`\sqrt2,\sqrt3`$. A lower bound for the least pure eigenvalue is that of

```math
M_s=\begin{pmatrix}1&-\sqrt6\,h/2\\-\sqrt6\,h/2&s^2\end{pmatrix},\qquad h=s(6-c)=6s-8s^2+6.
```

The first nonnegative correction bound divided by $`r`$ is nondecreasing up to $`s_*=(3+\sqrt{89})/10`$. Beyond it $`h`$ decreases and $`s^2,r`$ increase, so the positive part of the second bound divided by $`r`$ decreases. They meet at $`h=2(s^2-1)`$, or $`5s^2-3s-4=0`$. At $`s_*`$ choose $`Q=-(6-c)(x^Tx)\overline{y^Ty}`$. All three convexity conditions hold and scalar matrices attain the coupling bound. The least pure value $`a=3-2s_*^2`$ equals $`(4b_0+r)/5`$. Test the two Gram forms on this unit pure vector, the unit traceless block direction and $`I/\sqrt5`$ with weights $`5,4,1`$. Addition gives $`5(t+\alpha a)+(1-\alpha)(4b_0+r)\ge0`$, forcing equality in the claimed optimum. Theorem 4 still gives SOS without this restricted Gram ansatz.

**Theorem 7.** On real skew matrices of size $`n\ge4`$, convexity of

```math
a\,\mathrm{tr}((X^TX)^2)/2+\sum_{|I|=4} b_I\,\mathrm{Pf}(X_I)^2
```

implies $`a\ge0`$ and $`0\le b_I\le6a`$, hence SOS.

**Proof 9.** A single edge gives the first sign. Two disjoint edges on $`I`$ leave $`a(p^4+q^4)+b_Ip^2q^2`$. The paths $`(1,t)`$ and $`(1+t,1-t)`$ give $`b_I/2`$ and $`6a-b_I`$ in the divided Hessian. The trace term is half the sum of the squared entries of $`X^TX`$. The box alone need not give convexity. In size five set $`a=1`$, only $`b_{1234}=6`$ nonzero, and use upper entries $`X_{12}=2+2t`$, $`X_{15}=1-t`$, $`X_{34}=2-2t`$. The second derivative at zero is negative.

## A rank-three test of the dual cone

Krebs and Gachechiladze [12] use generalized grid states to study high Schmidt numbers under the PPT constraint. Johnston and Lovitz [7] construct PPT states of large Schmidt number, including a lower bound of three in equal dimension six. Singh [8] establishes local dimension four as the minimum for Schmidt number three among general PPT states. Here we impose symmetric support and evaluate an entire ray against convex quartics.

**Theorem 8.** With indices from zero, put $`G=(e_1+e_5)(e_1+e_5)^T+e_0e_4^T+e_4e_0^T`$ and define

```math
S(t)_{ij,kl}=46\,\mathbf1_{i+j=k+l}(i+j)!(10-i-j)!+28800t\,G_{ij}G_{kl}.
```

For $`t>0`$ its Schmidt number is three. The integer matrix $`S(1)`$ is PPT. The PPT endpoint lies between $`5389329/10^6`$ and $`5389331/10^6`$. For every $`0\le t\le32`$ its pairing with every convex circle-invariant quartic is nonnegative.

**Proof 10.** Schmidt number is the least rank bound on matrices in a decomposition into vectorized outer products. The first term is separable. Take $`v_i=a^{5-i}b^i\zeta^{ij}`$ over eleventh roots indexed by $`j`$, with $`\zeta`$ primitive. Average the projectors on $`v^2`$ and sum over the twelve weighted nodes in Appendix B. The phases enforce equality of index sums and the moments supply the factorials. Since $`G`$ has rank three this gives the upper bound. The partial transpose splits by swap into sizes 21 and 15. Exact elimination gives positive pivots at the lower endpoint and a negative pivot at the upper one. Convexity of the PSD interval gives the bracket.

The first term has Hankel range. If a decomposition used only matrices of rank at most two, some member could be scaled to $`X=G+H`$ with Hankel $`H`$. Write $`X=VV^T`$ with two columns. The difference $`\Delta X_{ij}=X_{i,j+1}-X_{i+1,j}`$ annihilates $`H`$. Its nonzero upper entries are $`01=-1`$, $`03=14=1`$. Its rank is four by the Pfaffian on $`0,1,3,4`$. Concatenate the first and last five rows of $`V`$ horizontally to form $`Y`$. Then $`\Delta X=YJY^T`$ for the standard symplectic matrix $`J`$. Full column rank forces row two of $`Y`$ to vanish. Thus the rows of $`V`$ are $`(a,b,0,0,c,d)`$ and $`b^Tb=1`$, $`a^Tc=1`$, $`b^Tc=c^Tc=0`$ in bilinear notation. The Gram determinant of $`b,c,a`$ is $`-1`$, impossible in dimension two.

For the pairing let $`L`$ denote the contribution at zero and use the inner product weighted by $`\binom5i`$, with squared norm $`N`$. Give each normalized node $`u=v/\sqrt{N(v)}`$ probability proportional to its original weight times $`N(v)^2`$. The mass is $`M=46\cdot11!`$ and the second moment is $`I/6`$ in this metric, by expanding $`(a^2+b^2)^5`$ and using the same phase sum. Thus $`\mathbb E f(u)=L/M`$. For $`N(z)=1`$ put $`s=6|\langle u,z\rangle|^2`$ and $`h=(1+2s)/3`$. We have $`\mathbb E h=1`$ and the mean of $`6u\langle u,z\rangle/h`$ with density $`h`$ is $`z`$. Jensen and $`h^3\ge s^2`$ give $`f(z)\le36L/M`$. Restore the factor $`N(z)^2`$ for general $`z`$.

Write $`G=a^2+b^2/2-c^2/2`$ in tensor notation with $`a=e_1+e_5`$, $`b=e_0+e_4`$, $`c=e_0-e_4`$. Each has $`N=6`$. Any two summands add to a symmetric tensor of rank at most two, hence a symmetrized product by factoring a binary quadratic. Lemma 1 makes its $`W`$ value nonnegative. Adding the three pair inequalities gives $`W[G]\ge-f(a)-(f(b)+f(c))/4\ge-1944L/M`$. Finally $`28800\cdot32\cdot1944\le M`$. This proves the pairing assertion independently of PPT.

## Curvature tests and cyclic states

A rank condition leaves the actual Hessian inequalities unused. We now apply them to two one-variable reductions and to a family on five coordinates. We normalize balanced forms by $`F(I)=(m+1)I/2`$, as for $`\|z\|^4`$. For a trace-one symmetric state let $`R_{\rm bal}(\rho)`$ be the supremum of $`1-\mathrm{tr}(\rho W)`$ over such convex forms.

**Theorem 9.** Set $`P=|z_1|^2`$, $`Q=\sum_{i>1}|z_i|^2`$. In the zonal family

```math
(P+Q)^2-\sigma\big(m(m-1)P^2-4mPQ+2Q^2\big)
```

the maximum convex depth $`R=m(m-1)\sigma`$ for $`m\ge2`$ is the unique root in $`(0,1)`$ of

```math
2(7m-9)R^2-(m-1)(9m^2-5m+18)R+8m(m-1)^2=0.
```

It equals $`2/5`$ at $`m=2`$ and $`10/13`$ at $`m=5`$, and tends to $`8/9`$.

**Proof 11.** The subtracted polynomial has zero partial trace by its diagonal row sums. Write the coefficients as $`A,2B,C`$. For positive $`A,C`$ and nonnegative $`B`$ the two-norm argument of Theorem 1 gives convexity exactly at $`B^2\le9AC`$, with necessity by opposite radial directions. Multiplying $`9AC-B^2`$ by $`m(m-1)^2`$ gives the displayed quadratic. It changes sign between zero and one and is negative at $`8/9`$. At $`8/9-1/m`$ it is positive by the nonnegative forward differences of the polynomial obtained after multiplication by $`m^2`$, starting at two, checked through degree five. For $`R>1`$ the first axis is negative.

**Lemma 3.** On the real unit sphere in dimension $`n\ge2`$ put $`u=w_1`$. Consider fields $`V=((a_1-a_2-b)u^2+a_2)w+bu e_1`$. For a polynomial $`p`$ let its matrix be the sphere mean of $`D^2p(w)[V,V]`$ in parameters $`(a_1,a_2,b)`$. Use $`M_0`$ for $`\|w\|^4`$ and $`M_4`$ for

```math
\big((n+2)(n+4)u^4-6(n+2)u^2\|w\|^2+3\|w\|^4\big)/(n^2-1).
```

The largest generalized eigenvalue of $`(M_4,M_0)`$ exceeds one for $`n=2,3`$ and is below one for $`n\ge4`$.

**Proof 12.** Substitute the fields using $`\mathbb E u^{2k}/\mathbb E u^{2k-2}=(2k-1)/(n+2k-2)`$ through $`k=4`$ and zero odd moments. This gives $`n(n+2)M_0`$ with diagonal $`36,12(n^2-1),4(n-1)`$ and only off-diagonal pair $`12(n-1)`$ in positions one and two. Expanding the determinant and removing the zero root and a constant factor gives

```math
(n-1)^2(n+4)^2(n+6)\lambda^2-6n(n-1)(n+4)(n+6)\lambda+18n(n-2).
```

The discriminant is $`36n(n+6)(n+2)^2(n-1)^2(n+4)^2`$. The larger root is below one precisely when $`3\sqrt n<(n-2)\sqrt{n+6}`$, whose squared gap is $`(n-4)(n^2+6n-5)+4`$.

**Definition 3.** Index coordinates modulo five, put $`r_i=|z_i|^2`$ and use the sign-invariant form

```math
f_p=a\sum_i r_i^2+2\sum_{s=1}^2\sum_i\big(b_s r_i r_{i+s}+g_s\mathrm{Re}(\bar z_i^2 z_{i+s}^2)\big)
```

with $`p=(a,b_1,b_2,g_1,g_2)`$. Put $`m_s=b_s+g_s`$. In ket notation let $`d_i=|ii\rangle`$ and $`u_{ij}=(|ij\rangle+|ji\rangle)/\sqrt2`$ for distinct indices. Write $`[v,w]=vw^*+wv^*`$. For each $`s`$ set $`j=i-s,k=i+s`$ inside sums and define

```math
\begin{aligned}
D&=\sum_i d_i d_i^*,\qquad M_s=\sum_i(u_{ik}u_{ik}^*+[d_i,d_k]/2),\\
T_s&=\sum_i([d_i,u_{jk}]/\sqrt2+[u_{ji},u_{ik}]).
\end{aligned}
```

The pairings of $`D,M_s`$ with $`W_p`$ are $`5a,5m_s`$. Write $`W_H`$ for the Horn choice $`(1,-1,1,0,0)`$.

**Theorem 10.** In the cyclic sign-invariant PPT family of Gulati, Nechita and Singh [9], the states $`A D+B M_1`$ at $`(A,B)=(1/11,6/55),(81/905,100/905)`$ have rank ten and Horn values $`-1/11,-19/181`$. At the endpoint $`5A_*=1/\sqrt5`$, $`5B_*=1-1/\sqrt5`$ the rank is eight. For comparison $`f_{(1,1,3,0,0)}`$ has a Hessian represented by 46 squares.

**Proof 13.** The matrices are fixed by partial transpose. On the diagonal kets the eigenvalues are $`A+B\cos(2\pi j/5)`$, and the other supported block is $`B I_5`$. Thus normalization and the positive boundary give the stated endpoint. The Horn value is $`5(A-B)`$. For nonnegative inputs $`(a,b,c,d,e)`$ the Horn polynomial is $`(a-b+c-d+e)^2+4be+4a(d-e)`$ when $`d\ge e`$. Otherwise use $`(a-b+c+d-e)^2+4bd+4c(e-d)`$. Putting $`r_i`$ into this polynomial shows why the negative pairings certify entanglement.

For the Hessian write $`x_i,h_i`$ for the two real components of coordinate and direction. Expanding the divided Hessian of the comparison form gives

```math
3\big(\sum_i x_i\cdot h_i\big)^2+\sum_i\det(x_i,h_i)^2+
\sum_{i,s} c_s\|x_i h_{i+s}^T+(-1)^s h_i x_{i+s}^T\|^2,
```

where $`(c_1,c_2)=(1,3)`$. The matrix norms contribute forty squares. The code compares all 145 monomials.

**Theorem 11.** For the endpoint state, the optimal upper bound on $`R_{\rm bal}`$ from the two fixed relative phases $`0,\pi/2`$ and the auxiliary tests below is

```math
1-\frac{1}{\sqrt5 L_*},\qquad L_*=\frac{3\sqrt5+2\sqrt7+1}{12}.
```

The bound rounds to $`0.5871781318`$. Optimality is confined to these tests.

**Proof 14.** Average under signs, shifts and conjugation. Even index multiplicities leave 35 entries among 225 in the symmetric monomial matrix. Shifts and conjugation leave the five coefficients of Definition 3. Balance reads $`a+b_1+b_2=3`$. The divided Hessian tests have coefficient rows, up to positive factors,

```math
\begin{aligned}
D'&=(0,1,0,1,0),\qquad C=(1,1,0,3,0),\\
A(x)&=(3(1+x^2),6x-x^2,-1-2x,6x-x^2,-1-2x),\\
B(y)&=(3(1+y^2),6y-y^2,-1-2y,6y+y^2,1+2y).
\end{aligned}
```

Use the axis pair and $`(1,-i),(-i,1)`$ for the first two rows. For the last two use $`z=(1,t,t,1,0)`$ or $`(1,-u,iu,-i,0)`$, negating the last two nonzero entries for the direction, with $`x=t^2,y=u^2`$. The combination

```math
(1+2y)A(x)+(1+2x)B(y)+(1+2x)(1+2y-y^2)C
```

gives $`C_2(a+b_1+b_2)\le C_a a+C_1m_1`$ when the multipliers are nonnegative. Here $`C_2=2(1+2x)(1+2y)`$ and direct cancellation gives

```math
\frac{C_a}{3C_2}=\frac{1+x^2}{2(1+2x)}+\frac{3+3y+y^2}{3(1+2y)}.
```

The minima are at $`x=(\sqrt5-1)/2`$, $`y=(\sqrt7-1)/2`$ by completing squares. The multipliers are positive there, $`0<C_1<C_a`$, and $`B_*/A_*>1`$. Thus $`m_1\ge0`$ yields the stated bound. To certify equality for the tests, put $`U=3(\sqrt5-1)/2`$, $`V=\sqrt7-1`$ and take

```math
p=(1,1/2,(U+V)/2,-1/2,(U-V)/2).
```

The first rows vanish, and the other rows reduce to $`3(1+x^2)-(1+2x)U`$ and $`3+2y^2-(1+2y)V`$, nonnegative squares. Rescale to balance. No assertion of global convexity of this tuple is required.

For integer rows scale $`A,B`$ by the fourth power of the denominator of $`t,u`$. At $`(4/5,9/10)`$ multipliers $`(1048,57,1119423)`$ on $`A,B,C`$ give $`(C_a,C_1,C_2)=(9708018,8749358,2986800)`$. For the two rank-ten states the resulting upper bounds are $`10331033/17798033`$ and $`171893143/292858543`$. At $`(11/14,10/11)`$ multipliers $`(12947,28616,825314056)`$ give $`(7224429673,6492373053,2222948112)`$. The cross product improvement in $`3C_2/C_a`$ against $`1493400/1618003`$ is $`1246868522808`$.

**Theorem 12.** For any convex form we have $`|\langle T_s,W\rangle|\le2\langle M_s,W\rangle`$. Thus the contribution of $`bM_s+\eta T_s`$ is nonnegative for $`b\ge0`$, $`|\eta|\le b/2`$. The two symmetric PPT states

```math
\rho_1=(18D+22M_1+2M_2+T_1)/210,\quad
\rho_2=(35D+41M_1+4M_2+5T_1+2T_2)/400
```

have rank fifteen and Horn values $`-1/21,-1/40`$.

**Proof 15.** Sum the divided Hessians at $`e_{i+s}\pm e_{i-s}`$ in direction $`e_i`$. Expansion gives exactly the pairing with $`2M_s\pm T_s`$. The two signs force the stated bound before any averaging. Sign averaging alone would discard $`T_s`$. Partial transpose fixes the matrices, and rational symmetric elimination verifies positivity and rank. For the remaining terms average as in Theorem 11. Write $`t_s=\langle T_s,W\rangle/5`$. Then

```math
\begin{aligned}
42\langle\rho_1,W\rangle&=18a+22m_1+2m_2+t_1\ge18a+20m_1,\\
80\langle\rho_2,W\rangle&=35a+41m_1+4m_2+5t_1+2t_2\ge35a+31m_1.
\end{aligned}
```

For both integer triples $`10C_a>9C_1`$ and $`35C_1>31C_a`$. Use $`m_1\ge0`$ in the first comparison and $`a\ge0`$ in the second. The bounds on $`R_{\rm bal}`$ are $`1-9C_2/(7C_a)`$ and $`1-93C_2/(80C_1)`$. The first triple yields $`6845821/11326021`$ and $`5277203/8749358`$. The second yields values below $`0.604388`$ and $`0.601968`$ respectively.

## Open cases

The following questions remain open in this study.

| Setting | Question |
| --- | --- |
| Circle symmetry, $`m\ge6`$, $`n_-\le3`$ | Does the SOS implication extend beyond Theorem 1? |
| Circle symmetry, $`m=5`$, $`n_-\ge4`$ | Does convexity imply SOS without further symmetry? |
| Real quartics, $`6\le n\le78`$ | Is there a convex non-SOS form in this range? |

Convex quartics in at most four variables are sums of squares [2], and so are convex quartics in five variables [10]. Convex quartics that are not sums of squares exist in 79 and more variables [11].

## Appendix A. Integer certificates

**The moment bound.** Diagonalize a unit $`H`$ with eigenvalues $`s_i\sqrt{q_i}`$, $`s_i=\pm1`$, $`\sum q_i=1`$. One sign is immediate by positivity. Up to negation use one through $`\lfloor m/2\rfloor`$ plus signs and order the $`q_i`$ decreasingly within each sign. Define $`C_{ij}=\sqrt{q_iq_j}\,b_{ij}`$ with $`b`$ as in Theorem 5. Then $`C`$ is entrywise nonnegative, $`C\preceq\mathrm{diag}(q)`$, $`\sum C_{ij}\le1`$ and $`\Phi(H)=s^TCs`$. For any nonnegative $`w`$ we combine three tests.

First, $`w^TCw\le\sum w_i^2q_i`$. Second, the sum of $`w_iw_jC_{ij}`$ over ordered opposite signs is at most $`K_{ab}`$ times the corresponding sum over equal signs. Use Lemma 1 on the diagonal matrices with entries $`w_i\sqrt{q_i}`$ on each sign separately. The counts $`a,b`$ count positive weights there. The checker rounds $`K_{ab}`$ upward to a millionth by squaring integers. Third,

```math
\sum_{ij}(2+4s_i s_j-3\delta_{ij})w_iw_j C_{ij}\ge0.
```

To obtain it average the phases separately. The form becomes $`\sum b_{ii}|z_i|^4+4\sum_{i<j}b_{ij}|z_i z_j|^2`$. Use $`|z_i|^2=w_i\sqrt{q_i}`$ and direction $`(s_i z_i)`$ in the divided Hessian.

The initial simplex has vertices uniform on a nonempty prefix of one sign block and zero elsewhere. The barycentric weights are $`k(q_k-q_{k+1})`$ in each block with terminal zero. Bisect the indicated edge at its midpoint, replacing opposite endpoints in the children. Nonnegative multipliers at a leaf give $`M:C\le l\cdot q`$. Put $`e=\max(0,\max_{ij}(-s_i s_j-M_{ij}))`$. Then $`-\Phi(H)\le l\cdot q+e`$. The convex function $`l\cdot q+e+\beta_m\sum q_i^2`$ is bounded by its largest vertex value. The three files cover5, cover6 and cover7 use respectively 34, 464 and 548 leaves, with 170, 2784 and 3836 vertex checks. Their ceilings in units of $`10^{-10}`$ are 4229680761, 4359784003 and 4469778117. These prove the constants in Theorem 2.

**The radial estimate.** Normalize $`F(I)=I`$. In dimension six scale a traceless direction by its operator norm to get ordered eigenvalues $`1=p_1\ge\cdots\ge p_6\ge-1`$ of sum zero. Write $`s=p^Tp`$. We check

```math
p^Tbp+h e_1^Tbp+c(s^2+hs)\ge0
```

using one-based indices here. For $`h=0,c=333/2000`$ this is exactly the required cost bound. Pad smaller dimensions by independent fourth powers. For $`h=9/10,c=59/400`$ and $`F(N)=-aN`$, the first two terms equal $`-a(s+h)`$. Only for eigenvectors does this give the improved cost $`a/s\le59/400`$, or $`177/400`$ for three of them. Arbitrary linear combinations retain the first bound.

At a vertex only one plateau can lie strictly between the endpoints, since two could move while preserving the sum. The seven vertices, with exponents denoting repeats, are

```math
\begin{aligned}
&(1,(-1/5)^5),\ (1,0^4,-1),\ (1,(1/3)^3,(-1)^2),\ (1^2,(-1/2)^4),\\
&(1^2,(-1/3)^3,-1),\ (1^2,0^2,(-1)^2),\ (1^3,(-1)^3).
\end{aligned}
```

Cone from vertex 5 in zero-based order to the opposite faces 0126 and 01346. Coning the latter from 4 gives the bases 016 and 036. The separate 774-leaf certificate constructs its own triangulation by coning recursively from the least vertex of each face. For $`p=\sum t_i u_i`$ on a leaf, set $`s_i=\|u_i\|^2`$, $`R=\max s_i`$. The variance identity and $`\sum t_i s_i+s\le2R`$ give

```math
s^2\ge\sum_{ij}t_i t_j(s_i s_j-R\|u_i-u_j\|^2).
```

Polarize the other terms using $`\sum t_i=1`$. For each pair subtract free row-sum multiples and nonnegative multiples of

```math
3\sum_i b_{ii}v_i^2+\sum_{i<j}b_{ij}(8v_iv_j+4|v_iv_j|)\ge0,
```

the averaged Hessian test above with $`|z_i|^2=|v_i|`$ and direction signs from $`v_i`$. Charge six times the worst negative coefficient on ordered entries since $`\sum b_{ij}=6`$. All pair bounds are positive. The independent 774 and 768 leaf calculations use 11610 and 11520 comparisons at $`h=0`$. The eigenvector calculation uses 890 leaves and 13350 comparisons.

**Representation cones.** For each triple $`(x,y,s)`$ in the spin data use the necessary test $`2B(P_x,P_y)+s\mathrm{Re}\langle x^2,Wy^2\rangle\ge0`$ in monomial coordinates. Sign minus uses $`iy`$. The projection matrices are obtained by Lagrange interpolation on the Casimir spectrum. In dimension $`d`$ of the coefficient space, take all sets of $`d-1`$ rows and retain both signs of the nonzero cofactor vector whenever feasible. Full column rank ensures pointedness, and active rows at a ray have rank $`d-1`$. The counts of PPT rays, selected tests and test-cone rays are $`(4,3,3),(6,4,4),(8,6,8)`$. All pairings are nonnegative. Only the real SOS dual is used.

## Appendix B. Data and formal scope

The nodes $`(a,b)`$ for Theorem 8 are $`(1,0),(1,1),(2,1),(3,1),(3,2),(4,1)`$ and their reverses, retaining both copies at equality. The respective weights before the phase average are

```math
\frac{1289426575}{36},\quad\frac{71019998}{375},\quad\frac{449443}{24696},\quad
\frac{160126}{14567553},\quad\frac{2269571}{1120581000},\quad\frac{146303}{2427925500}.
```

For $`0\le s\le10`$ the weighted sum of $`a^{20-2s}b^{2s}`$ is $`46s!(10-s)!`$. The matrix file `symmetric6.txt` orders rows and columns by $`6i+j`$. The function `cover_774` replays the independent 774-leaf tree. The four Python checks replay integer certificates, coefficient comparisons and selected examples. The analytical arguments above establish the general statements.

The Lean 4.35.0 sources use at most the standard axioms of propositional extensionality, classical choice and quotient soundness. The exported entry points are listed at the end of each file. Axis formalizes the pair and row bounds, numerical radius factorization and SOS implication from a tangent inequality. The fixed point, minimax argument, rank reduction and limiting step are paper proofs. The moment and representation certificates have no Lean dependency.

RealForms proves that every convex real quartic in at most five variables is a sum of squares (`RealTheory.convex_quartic_sos`, the theorem of [10]). CircleForms proves that every convex circle-invariant quartic in complex dimension at most four is a real sum of squares (`CircleTheory.convex_circle_quartic_sos`). Both support BalancedShift, including reduction at a zero. In BalancedShift, `CircleTheoryFive.convex_circle_quartic_five` proves the real SOS conclusion after the 11/125 shift. The Hermitian SOS conclusion of Theorem 5 follows from the argument in Section 5.

SplitForms proves the normalized split implication conditional on the external decomposition theorem, the Pfaffian result and the scalar extremizer calculation. The uniform scalar maximum and the semidefinite extension use the paper arguments. Schmidt proves the Schmidt number and the convex pairing estimate. The PPT interval uses separate arithmetic. Grade C denotes restricted arithmetic or coefficient statements. AxisNumbers and Arithmetic use no axioms. Shield checks integer second differences and implications of cuts, including a conditional second-state inequality, within the standard axiom allowance.

Run the verifier with the command `python -I -B -X utf8 verify.py`. The option `--force-fail` changes certificate data in memory. Each of the four checks must detect a change. The output field `'EXIT=1'` identifies this negative control.

On 29 December 2026 we searched arXiv, GitHub repositories and open pull requests, Zenodo and DataCite for U(1)-invariant convex quartics and Hermitian sums of squares and found no prior publication establishing the negative index results of Theorems 1 and 2.

## References

[1] G. Blekherman. Convex forms that are not sums of squares. arXiv:0910.0656.

[2] B. El Khadir. On sum of squares representation of convex forms and generalized Cauchy-Schwarz inequalities. arXiv:1909.07546.

[3] Y. Mao and J. Wang. Every convex ternary sextic is a sum of squares. arXiv:2612.18636.

[4] A. A. Ahmadi and P. A. Parrilo. A complete characterization of the gap between convexity and SOS-convexity. arXiv:1111.4587.

[5] E. Størmer. Positive linear maps of operator algebras. Acta Mathematica 110 (1963), 233-278.

[6] S. L. Woronowicz. Positive maps of low dimensional matrix algebras. Reports on Mathematical Physics 10 (1976), 165-183.

[7] N. Johnston and B. Lovitz. PPT states of almost maximal Schmidt number. arXiv:2609.11849.

[8] G. Singh. Schmidt number of two-ququart PPT states and indecomposable 2-positive maps. arXiv:2612.20617.

[9] A. Gulati, I. Nechita and S. Singh. Entanglement in cyclic sign invariant quantum states. arXiv:2501.04786.

[10] K. Kim. Sums of squares for convex quinary quartics and ternary octics. Zenodo (2026). DOI 10.5281/zenodo.25673474.

[11] K. Kim. Explicit convex quartic forms in 136, 125, 112, 81, and 79 variables that are not sums of squares, with Lean 4 proofs for 136 and 112 variables. Zenodo (2026). DOI 10.5281/zenodo.25735041.

[12] R. Krebs and M. Gachechiladze. High Schmidt number concentration in quantum bound entangled states. arXiv:2402.12966.

## AI Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

