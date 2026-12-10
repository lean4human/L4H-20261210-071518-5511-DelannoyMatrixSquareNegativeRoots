# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Negative roots of the original Delannoy matrix square

## Original statement

    Let $D(n,k)$ be the number of lattice paths from $(0,0)$ to $(n-k,k)$ using steps $(1,0)$, $(0,1)$, and $(1,1)$, with $D(n,k)=0$ for $k>n$. Define $G(n,k)=\sum_{j=k}^n D(n,j)D(j,k)$ and $G_n(z)=\sum_{k=0}^n G(n,k)z^k$. Prove that for every $n\in\mathbb{N}$ and $z\in\mathbb{C}$, $G_n(z)=0$ implies $\operatorname{Im}z=0$ and $\operatorname{Re}z<0$.

## Source or original work

    Jianxi Mao and Lijie Wang, The Narayana transformation, arXiv:2607.01572v1 (2 July 2026), Section 4, Conjecture 4.1.

## Definitions and assumptions

    The path-count formula in the Lean input groups paths by the number of diagonal steps. The quantifiers range over all natural $n$ and all complex $z$. No root-count, interlacing, recurrence-stability, or surrogate-family assumption is added.
