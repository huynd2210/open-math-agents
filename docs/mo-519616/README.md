# How often is one less than an integer a sum of its distinct divisors?

**The natural density is zero.** This answers [G. Melfi’s MathOverflow question 519616](https://mathoverflow.net/questions/519616). It also follows that almost all odd abundant numbers, in the sense of relative density, lie outside [OEIS A125225](https://oeis.org/A125225). An explicit family below answers Robert Israel’s question in that entry.

Let $D(n)$ be the positive divisors of $n$, let $\tau(n)=|D(n)|$, and put

$$
S=\{n\ge1: n-1=\sum_{d\in A}d\text{ for some }A\subseteq D(n)\}.
$$

With natural logarithms, the bound proved here is

$$
|S\cap[1,X]|\ll X\frac{\sqrt{\log\log X}}{(\log X)^{3/2-\sqrt2}}.
$$

The exponent $3/2-\sqrt2$ is positive. The proof uses only finite products, geometric series and elementary estimates.

## The constraint from one prime

Suppose $n=mp\in S$ with $p$ prime. Delete all multiples of $p$ from a witnessing set $A$, leaving $T$. Every $d\in T$ divides $m$, since $d\mid mp$ and $p\nmid d$. This works even if $p\mid m$. Reducing the sum modulo $p$ gives

$$
p\mid 1+\sum_{d\in T}d,\qquad T\subseteq D(m).
$$

For each fixed $m$ there are at most $2^{\tau(m)}$ possible positive integers on the right, each at most $1+m^2$. The added one is essential to exclude a zero that would be divisible by every prime.

**An explicit consequence.** Since $945=3^3\cdot5\cdot7$, its divisor sum is $40\cdot6\cdot8=1920$. For every prime $p>1921$, the integer $945p$ is odd and abundant, since $1920(p+1)>2\cdot945p$. It cannot belong to $S$, because the positive integer above would be at most $1921<p$. For example, take $p=1931$, giving **1,824,795**.

## A finite bound

Write $\Psi(X,Y)$ for the number of positive integers at most $X$ with no prime factor exceeding $Y$, including 1. Put $E(X,L)=\#\{n\le X:\tau(n)>L\}$, counting positive integers. For integers $Y>1,L\ge0,K\ge1$ with $Y^K>X^2+1$,

$$
|S\cap[1,X]|\le \Psi(X,Y)+E(X,L)+\lfloor X/Y\rfloor\,2^L K. \tag{1}
$$

Indeed, any remaining $n$ has a prime factor $p>Y$ and $\tau(n)\le L$. Thus $m=n/p\le X/Y$ and $\tau(m)\le L$. For each of the at most $2^L$ subsets of $D(m)$, the displayed positive integer has at most $K$ distinct prime factors larger than $Y$, by multiplying them. Each pair $(m,p)$ determines $n$.

## Two elementary estimates

For real $z\ge3$, summing $\log n$ up to $z$ and keeping only the first copy of each prime factor gives

$$
\sum_{p\le z}\frac{\log p}{p}\le 2\log z,
$$

since $\lfloor z/p\rfloor\ge z/(2p)$. Here and below $p$ denotes a prime. Put $b=1+1/\log z$. Using $1-e^{-u}\le u$ for $u\ge0$, then expanding a finite Euler product and bounding the series by an integral, gives

$$
\sum_{p\le z}\frac1p
\le 2+\sum_{p\le z}p^{-b}
\le 2+\log\prod_{p\le z}(1-p^{-b})^{-1}
\le 2+\log(1+\log z). \tag{2}
$$

**Divisor counts.** Define a multiplicative function $h$ by $h(1)=1$ and $h(p^j)=\sqrt{j+1}-\sqrt j$ for $j\ge1$. Telescoping on prime powers gives $\sqrt{\tau(n)}=\sum_{d\mid n}h(d)$. All increments are positive and at most $a=\sqrt2-1$. Consequently

$$
\sum_{n\le X}\sqrt{\tau(n)}
\le X\sum_{d\le X}\frac{h(d)}d
\le X\prod_{p\le X}\left(1+\frac{a}{p-1}\right)
\ll X(\log X)^a,
$$

by (2), since $\sum_{p}1/(p(p-1))\le1$. Hence $E(X,L)\ll X(\log X)^a/\sqrt L$ for $L\ge1$.

**Smooth numbers.** For $\log Y\ge4$ take $s=1-1/\log Y$. Weighting each counted integer by $(X/n)^s\ge1$ yields

$$
\Psi(X,Y)\le X^s\prod_{p\le Y}(1-p^{-s})^{-1}\ll X^s\log Y.
$$

For the last step, the logarithm of the product is $\sum_{p\le Y}p^{-s}+O(1)$ uniformly, since $s\ge3/4$ and $\sum_{n\ge2}n^{-3/2}<\infty$. Also $p^{-s}-1/p\le e\log p/(p\log Y)$ by the mean value theorem. The first prime estimate and (2) now give the claim.

## Choosing the cutoffs

For all sufficiently large integers $X$ take

$$
Y=\left\lfloor\exp\left(\frac{\log X}{2\log\log X}\right)\right\rfloor,
\quad L=\left\lfloor\frac{\log Y}{2\log 2}\right\rfloor,
\quad K=1+\left\lfloor\frac{\log(X^2+1)}{\log Y}\right\rfloor.
$$

Rounding down gives $\log Y\le\log X/(2\log\log X)$. Hence $X^s=X\exp(-\log X/\log Y)\le X/(\log X)^2$, so the smooth term is $O(X/\log X)$. The last term of (1) is at most $XK/\sqrt Y$, also $O(X/\log X)$ since $K=O(\log\log X)$ and $\sqrt Y$ grows faster than any fixed power of $\log X$. Finally $L\asymp\log X/\log\log X$, giving the stated bound from the divisor-count estimate.

Every odd multiple of 945 is abundant, by scaling the proper divisors of 945. Thus odd abundant numbers have lower density at least $1/1890$, which justifies the relative-density assertion.

## Verification

[Divisors.lean](Divisors.lean) proves the prime constraint, the entire odd abundant counterexample family, the explicit example and (1) unconditionally. It also checks the limit deduction given three asymptotic inputs. The elementary estimates and cutoff calculations establishing those inputs are proved above in prose. The file uses Lean and Mathlib v4.33.1. Copy it into a Mathlib checkout and run `lake env lean Divisors.lean`.

The independent [subset-sum check](check.py) reproduces the first 1,000 terms in the [OEIS table](https://oeis.org/A125225/b125225.txt) through 5,920 and checks 1,824,795 directly. Run it with Python 3 and curl.

This is an AI-generated mathematical note for independent review.


