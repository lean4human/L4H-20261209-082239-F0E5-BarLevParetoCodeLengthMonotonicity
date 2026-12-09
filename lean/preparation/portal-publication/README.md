# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bar-Lev’s Conjecture 2 on Pareto monotonicity in code length

## Original statement

    Let $\mathbb{F}_q$ be a finite field and let $s_1,s_2$ be positive integers. Put $k=s_1+s_2$, and suppose $n\ge k$ and $\max\{s_1,s_2\}\ge 2$. Let the two files be the coordinate subspaces of $\mathbb{F}_q^k$
    $$
    F_1=\operatorname{span}_{\mathbb{F}_q}\{e_1,\ldots,e_{s_1}\},
    \qquad
    F_2=\operatorname{span}_{\mathbb{F}_q}\{e_{s_1+1},\ldots,e_k\}.
    $$
    For a rank-$k$ generator matrix $G$, let $E_i(G)$ be the expected number of draws until the sampled columns first span a subspace containing $F_i$.
    
    Bar-Lev conjectures that for every rank-$k$ matrix $G\in\mathbb{F}_q^{k\times n}$, there exists a rank-$k$ matrix $G'\in\mathbb{F}_q^{k\times(n+1)}$ such that $E_i(G')\le E_i(G)$ for both $i=1,2$. The assertion is for every finite field and every choice of the stated parameters.

## Source or original work

    Daniella Bar-Lev, Coded Information Retrieval for Block-Structured DNA-Based Data Storage, arXiv:2603.17154v2 (19 July 2026). DOI 10.48550/arXiv.2603.17154. §VII-A, p. 38, Conjecture 2 (with Remark 9, pp. 37–38). See §II-A, pp. 5–6, for the model and Definitions 1 and 3, and §III, p. 11, Problem 1 and equation (5), for the achievability region.

## Definitions and assumptions

    For a matrix with $m$ columns, the draws are independent and each draw chooses a physical column index uniformly from $\{1,\ldots,m\}$, with replacement. Repeated and zero columns retain their physical indices. The field, the dimension and the file split are the same for $G$ and $G'$. Any rank-$k$ matrix of the indicated size is eligible as $G'$.
