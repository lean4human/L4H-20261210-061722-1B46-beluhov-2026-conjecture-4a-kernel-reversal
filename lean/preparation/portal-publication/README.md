# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Beluhov’s Conjecture 4(a) on reversal symmetry in the Gale–Robinson restricted kernel

## Original statement

    Let $t=(n_1,n_2,n_3)$ be a proper Gale–Robinson type of order $n=n_1+n_2+n_3$. Thus its entries are pairwise distinct positive integers and $\gcd(n_1,n_2,n_3)=1$. Work over the rational function field $K=\mathbb{Q}(\alpha_1,\alpha_2,\alpha_3)$ in three independent indeterminates. In the polynomial ring $K[x_0,\ldots,x_{n-1}]$, put
    $$
    Q_t=\alpha_1x_{n_1}x_{n_2+n_3}+\alpha_2x_{n_2}x_{n_3+n_1}+\alpha_3x_{n_3}x_{n_1+n_2}.
    $$
    
    Let $\Upsilon^{\boxtimes}$ be the $K$-linear span of the monomials $x_0^{d_0}\cdots x_{n-1}^{d_{n-1}}$ with nonnegative integer exponents satisfying
    $$
    \sum_{i=0}^{n-1}d_i=n,\qquad \sum_{i=0}^{n-1}i\,d_i=\frac{n(n-1)}{2}.
    $$
    For odd $n$, also impose the following two conditions.
    $$
    \sum_{\substack{0\le i<n\\2\mid i}}d_i=\frac{n+1}{2},\qquad
    \sum_{\substack{0\le i<n\\2\nmid i}}d_i=\frac{n-1}{2}.
    $$
    
    Define the linear map $\phi_t$ on $\Upsilon^{\boxtimes}$ by the following formula.
    $$
    \phi_t(\Phi)=x_0^{n-2}Q_t\Phi(x_0,\ldots,x_{n-1})-\Phi(x_0x_1,\ldots,x_0x_{n-1},Q_t).
    $$
    Write $\Omega_t^{\boxtimes}=\ker\phi_t$. For every proper type $t$, does every $\Phi\in\Omega_t^{\boxtimes}$ satisfy the following identity?
    $$
    \Phi(x_0,x_1,\ldots,x_{n-1})=\Phi(x_{n-1},x_{n-2},\ldots,x_0).
    $$

## Source or original work

    Nikolai Beluhov, Diamond Determinants and Somos Sequences, arXiv:2602.24239v2 (17 June 2026). §10, Conjecture 4(a), printed and PDF p. 24. The paragraph immediately before Conjecture 3 specifies the parity-dependent gauge space and the restricted kernel.

## Definitions and assumptions

    The monomial constraints use the parity-dependent gauge space $E$ from §2, as prescribed in §10. Reversal sends $x_i$ to $x_{n-1-i}$ and fixes the coefficient field $K$ pointwise.
