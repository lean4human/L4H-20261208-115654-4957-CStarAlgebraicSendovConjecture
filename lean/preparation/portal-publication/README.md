# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    C*-Algebraic Sendov’s Conjecture (Krishna, Conjecture 2.5)

## Original statement

    For each $j\in\{1,\ldots,n\}$, must there exist $b\in A$ such that $p'(b)=0$ and $b\in D_A^*(a_j,1)$?

## Source or original work

    K. Mahesh Krishna, C*-Algebraic Gauss–Lucas Theorem and C*-Algebraic Sendov’s Conjecture, arXiv:2203.06916v1 (2022). §2, Conjecture 2.5, p. 3. Definition 2.3 gives the disc, and equation (1) is in Theorem 2.2, p. 2. Theorem 2.6 on p. 3 proves the degree-two case.

## Definitions and assumptions

    Let $A$ be a unital complex C*-algebra with identity $1_A$. Write $\le$ for its C*-order and define the closed unit disc centered at $c\in A$ by
    
    $$
    D_A^*(c,1)=\{z\in A:(z-c)(z-c)^*\le 1_A\}.
    $$
    
    Take $n\ge 2$ and $a_1,\ldots,a_n\in D_A^*(0,1)$. Form $p(z)=(z-a_1)\cdots(z-a_n)$ and define its formal derivative by
    
    $$
    p'(z)=\sum_{j=1}^{n}(z-a_1)\cdots\widehat{(z-a_j)}\cdots(z-a_n)
    \qquad (z\in A).
    $$
    
    The hat indicates the omitted factor. Each product keeps the original order of its remaining factors. Assume $p'$ has roots $b_1,\ldots,b_{n-1}\in D_A^*(0,1)$. For each $k$ assume there are weights $\omega_{k1},\ldots,\omega_{kn}\in A$ with $0\le\omega_{kj}$ for every $j$ and
    
    $$
    b_k=\sum_{j=1}^{n}\omega_{kj}a_j,\qquad
    \sum_{j=1}^{n}\omega_{kj}=1_A. \tag{1}
    $$
