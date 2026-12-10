# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Negative roots of the original Delannoy matrix square

## Original statement

    Let $D(n,k)$ be the number of lattice paths from $(0,0)$ to $(n-k,k)$ using steps $(1,0)$, $(0,1)$, and $(1,1)$, with $D(n,k)=0$ for $k>n$. Define $G(n,k)=\sum_{j=k}^n D(n,j)D(j,k)$ and $G_n(z)=\sum_{k=0}^n G(n,k)z^k$. Prove that for every $n\in\mathbb{N}$ and $z\in\mathbb{C}$, $G_n(z)=0$ implies $\operatorname{Im}z=0$ and $\operatorname{Re}z<0$.

## Source or original work

    Jianxi Mao and Lijie Wang, The Narayana transformation, arXiv:2607.01572v1 (2 July 2026), Section 4, Conjecture 4.1. The Conjecture 4.1 clause for the square matrix is on p. 11.

## Definitions and assumptions

    The path-count formula in the Lean input groups paths by the number of diagonal steps. The quantifiers range over all natural $n$ and all complex $z$. No root-count, interlacing, recurrence-stability, or surrogate-family assumption is added.

## Source attribution

Authors: Jianxi Mao, Lijie Wang

Location: Section 4, Conjecture 4.1, p. 11, D² clause.

The fixed TrureTuring declarations source_correspondence and upper_circle_roots establish prerequisites and a partial root count only. No complete formal proof or disproof of this target is registered.

Previous manuscript commit: `c247ee2cd4b2069f47b0d9917ac15cfaacfc540b`

## 中文题面

设 $D(n,k)$ 表示使用步长 $(1,0)$、$(0,1)$ 和 $(1,1)$ 从 $(0,0)$ 到 $(n-k,k)$ 的格路数，并约定 $k>n$ 时 $D(n,k)=0$。定义 $G(n,k)=\sum_{j=k}^n D(n,j)D(j,k)$ 以及 $G_n(z)=\sum_{k=0}^n G(n,k)z^k$。证明对每个 $n\in\mathbb{N}$ 和 $z\in\mathbb{C}$，若 $G_n(z)=0$，则 $\operatorname{Im}z=0$ 且 $\operatorname{Re}z<0$。

## 中文来源说明

Jianxi Mao、Lijie Wang，《The Narayana transformation》，arXiv:2607.01572v1（2026 年 7 月 2 日），第 4 节第 4.1 猜想。 第 4.1 猜想涉及平方矩阵的子句见第 11 页。
