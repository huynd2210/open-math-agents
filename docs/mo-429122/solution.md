# Positive Jacobian entries do not force global invertibility

**Answer to [MathOverflow 429122](https://mathoverflow.net/questions/429122).**
The conclusion holds in dimensions one and two. In every dimension $n\ge3$
there is a surjective real analytic map with strictly positive Jacobian entries
and everywhere positive determinant for which the origin has three preimages.

The [repository statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-429122.lean)
and its [existing proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-429122.lean)
concern only dimension one. This argument addresses the original question.

## A surjective plane map with three sheets over zero

Identify the plane with the complex numbers. Set
$$
h(u)=\left(\frac{u^2-1}{u^2+1}\right)^2,\qquad
z(u,v)=u+i\left(h(u)+v-\sqrt{1+v^2}\right),\qquad
P(z)=z^3-3z.
$$
The map $z$ is an orientation-preserving analytic diffeomorphism onto
$D=\{x+iy:y<h(x)\}$. Indeed $v-\sqrt{1+v^2}$ increases from $-\infty$ to
$0$ with positive derivative. For $s=h(x)-y>0$ the inverse is
$u=x,\ v=(1-s^2)/(2s)$.

The only critical points of $P$ are $\pm1$, both outside $D$. Yet $P(D)=\mathbb C$.
For any $w$, the three roots of $P(z)=w$, counted with multiplicity, sum to zero.
If any is nonreal, at least one has strictly negative imaginary part, hence lies in $D$.
If all are real, they cannot all belong to $\{-1,1\}$ since three signs cannot sum
to zero. Every other real point lies in $D$. In particular all three roots
$0,\pm\sqrt3$ of $P(z)=0$ lie in $D$.

Thus $G=(\Re P(z),\Im P(z))$ is onto, and
$$
\det DG=|3z^2-3|^2\left(1-\frac{v}{\sqrt{1+v^2}}\right)>0.
$$

## Making every partial derivative positive

For $x\in\mathbb R^n$, $n\ge3$, use the invertible linear coordinates
$$
t=\sum_{j=1}^n x_j,\qquad q_j=x_j-x_n\quad(1\le j<n).
$$
Write $u=q_1,v=q_2$, $R^2=\sum_{j<n}q_j^2$, and define
$$
H(q)=(G_1(u,v),G_2(u,v),q_3,\ldots,q_{n-1}),\qquad
T=400t(1+R^2+nt^2).
$$
Our map is
$$
F(x)=(T+H_1,\ldots,T+H_{n-1},T).
$$
Given an output, subtract its last coordinate from the others to recover
the desired value of $H$. Choose any preimage $q$ by surjectivity of $G$.
For fixed $q$, $T$ increases strictly from $-\infty$ to $+\infty$ as $t$
varies. This proves surjectivity. In the coordinate order $(q,t)$, the
input transformation has determinant $n$ (add the first $n-1$ rows to the
last). Subtracting the last output row from each other row gives a block
triangular derivative. Consequently
$$
\det DF=n\det DG\cdot400(1+R^2+3nt^2)>0.
$$

For any input coordinate derivative $\partial_j$, we have
$\partial_jt=1$ and $\|\partial_j q\|\le\sqrt{n-1}$. Hence
$$
\frac{\partial_jT}{400}\ge 1+R^2+3nt^2-2|t|R\sqrt{n-1}
\ge 1+\tfrac12 R^2,
$$
using $2|t|R\sqrt{n-1}\le R^2/2+2(n-1)t^2$.
On the other hand $0\le h\le1$ and
$|h'|=8|u|\,|u^2-1|/(1+u^2)^3\le4$.
Since $|\partial_j u|,|\partial_j v|\le1$, we obtain
$$
|\partial_j z|\le1+4+2=7,\qquad
|z|^2\le u^2+(2+2|v|)^2\le 8(1+R^2).
$$
Thus $|\partial_j P(z)|\le 21(|z|^2+1)\le189(1+R^2)$.
This also bounds each derivative of the unchanged coordinates of $H$.
It follows that every entry of $DF$ is at least $211+11R^2>0$.

For an explicit collision take $t=0$, all $q_j=0$ for $j\ge3$, and
$$
(u,v)\in\{(0,0),(\sqrt3,15/8),(-\sqrt3,15/8)\}.
$$
These give exactly the three roots above, so all map to zero.
The original coordinates are $x_n=(t-\sum_{j<n}q_j)/n$ and $x_j=q_j+x_n$.

## Why two dimensions are different

In dimension one the mean value theorem gives strict increase. In dimension
two write $F=(f,g)$. If two distinct points have the same $f$-value $c$,
strict coordinatewise increase forces them to have the form $(a,b),(d,e)$
with $a<d$ and $b>e$. For each $x\in[a,d]$,
$f(x,e)\le c\le f(x,b)$, so there is a unique $y(x)\in[e,b]$ with
$f(x,y(x))=c$. The implicit function theorem gives a $C^1$ graph since
$f_y>0$. Along it,
$$
\frac{d}{dx}g(x,y(x))=-\frac{\det DF(x,y(x))}{f_y(x,y(x))}.
$$
The derivative has constant nonzero sign, so the endpoint values of $g$
differ. This proves injectivity. With the assumed surjectivity the local
inverses therefore give a global $C^1$ inverse.
