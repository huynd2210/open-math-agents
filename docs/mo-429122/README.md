# A counterexample to global injectivity in dimension three

[Question on MathOverflow](https://mathoverflow.net/questions/429122) · [Lean proof](Counterexample.lean) · [Dimension-by-dimension argument](solution.md)

**The answer is no.** In dimension three a surjective real analytic map can have all nine partial derivatives strictly positive and its Jacobian determinant everywhere nonzero while taking two distinct points to zero.

The theorem `MO429122.counterexample` in [Counterexample.lean](Counterexample.lean) proves the requested $C^1$ counterexample. It uses $\mathbb R\times(\mathbb R\times\mathbb R)$ with the three coordinate derivatives as columns of the Jacobian. Run `lake env lean Counterexample.lean` inside a Mathlib v4.33.1 checkout with the file copied there. The final command prints the theorem's axioms.

## The construction checked by Lean

Put $u=x+y$, $v=x+2y$, $z=u+i(u^2-1-e^v)$, and $P(z)=z^3-3z$. Define

$$
T=t+200\left(u+u^3+\frac35u^5+\frac17u^7+e^{3v}\right),
\qquad F(x,y,t)=(T+\Re P(z),T+\Im P(z),T).
$$

The map to $z$ covers the region below the parabola $\Im z=(\Re z)^2-1$. Given $w$, the three roots $a_j+ib_j$ of $P(z)=w$, with multiplicity, sum to zero and their squares sum to six. Hence

$$
\sum_j (b_j-a_j^2+1)=-3-\sum_j b_j^2<0.
$$

At least one root lies in the region. This proves surjectivity of the plane map. Subtract the last output from the first two to recover $w$, choose a preimage, and solve for $t$. Taking $u=\pm\sqrt3$, $v=\log 2$ and $T=0$ gives two distinct inputs mapping to zero.

Subtracting the last Jacobian row from the others gives determinant $-e^v|3z^2-3|^2$. Both critical points $\pm1$ lie on the excluded boundary.

For either horizontal partial let $c=\partial v\in\{1,2\}$, $E=e^v$, $X=1+u^2+E$. Each component of $P'(z)$ has magnitude at most $6X^2$, and $|2u-cE|\le2X$. Each component of the derivative of $P(z)$ therefore has magnitude at most $18X^3$. Since $X^3\le4((1+u^2)^3+E^3)$, the common derivative $200((1+u^2)^3+3cE^3)$ dominates this bound. All three derivatives in the last direction equal one.

The [separate written proof](solution.md) uses a different domain and common coordinate to obtain positive determinant in every dimension at least three. It also treats dimensions one and two. The Lean file proves the three-dimensional counterexample above.
