# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s second-kind Stirling triple-product conjecture

## Original statement

    Let $S(m,k)$ be the ordinary Stirling number of the second kind, the number of partitions of an $m$-element set into exactly $k$ nonempty blocks. Prove that for all integers $n,p,j$ with $1\le j\le p\le n$,
    
    $$
    S(p-1,j-1)\,S(n-1,p-1)\,S(n,j)
    \;\ge\;
    S(p,j)\,S(n,p)\,S(n-1,j-1).
    $$

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), A108. Section 2, printed page 4, first inequality of Conjecture 2.1.

## Definitions and assumptions

    The boundary values are $S(0,0)=1$, $S(0,k)=0$ for $k\ge 1$, and $S(m,0)=0$ for $m\ge 1$. The recurrence is
    
    $$
    S(m+1,k)=k\,S(m,k)+S(m,k-1)\qquad(m\ge 0,\ k\ge 1).
    $$
