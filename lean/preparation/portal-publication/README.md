# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gawron–Ulas Problem 4.2 on eventual alternating signs at higher orders of weighted partition sums

## Original statement

    Fix a set $A$ and an order $k$ as in the assumptions. Suppose there is an $N\in\mathbb N$ such that for every $n\in\mathbb N$ with $n\ge N$,
    $$
    (-1)^n S_{A,k}(n)\ge 0.
    $$
    Must it follow that for every $i\in\mathbb N$ there is an $N_i\in\mathbb N$ such that for every $n\in\mathbb N$ with $n\ge N_i$,
    $$
    (-1)^n S_{A,k+i}(n)\ge 0?
    $$
    The threshold $N_i$ may depend on $A$, $k$, and $i$.

## Source or original work

    Filip Gawron and Maciej Ulas, “Signs behaviour of sums of weighted numbers of partitions”, arXiv:2202.05221v1 (10 February 2022). §4, Problem 4.2, p. 11. See §1, pp. 1–2, for the partition count and §2, p. 3, for the weighted sum.

## Definitions and assumptions

    Let $\mathbb N=\{0,1,2,\ldots\}$, let $A\subseteq\mathbb N_{>0}$ be any set of allowed parts, and let $k\in\mathbb N$. For $j,n\in\mathbb N$, let $c_A(j,n)$ count unordered partitions of $n$ into exactly $j$ parts from $A$, with repetition allowed. Count the empty partition of $0$ once. Define
    $$
    S_{A,k}(n)=\sum_{j=0}^{n}(-1)^j j^k c_A(j,n),
    $$
    with $0^0=1$.
