# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s powers-of-two divisibility conjecture for OEIS A232686

## Original statement

    Let $A(x)\in\mathbb{Q}[[x]]$ be the unique formal power series satisfying
    
    $$A(0)=1,\qquad A'(x)=\bigl(A(xA'(x))\bigr)^2.$$
    
    Define the sequence by
    
    $$a(n)=n!\,[x^n]A(x)\qquad(n\in\mathbb{N}).$$
    
    Hanna’s conjecture is
    
    $$2^k\mid a(n)\qquad(k,n\in\mathbb{N},\ k\ge 3,\ n\ge 2k-1).$$
    
    The separately stated congruence $8\mid a(n)$ for $n\ge 5$ is the case $k=3$.

## Source or original work

    Paul D. Hanna, OEIS A232686, fourth congruence under %C “CONJECTURES.” Hanna added it in revision 3 on December 3, 2013. The quoted wording is from revision 16.

## Definitions and assumptions

    $\mathbb{N}=\{0,1,2,\ldots\}$, $A'$ is the formal derivative, and $[x^n]$ extracts the ordinary coefficient. The inner series $xA'(x)$ has zero constant term. The Lean statement includes existence and uniqueness of $A$ and represents the factorial-scaled coefficients by integers $a(n)\in\mathbb{Z}$. Divisibility is taken in $\mathbb{Z}$.
