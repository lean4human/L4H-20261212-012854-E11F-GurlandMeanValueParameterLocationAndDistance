# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Location and midpoint distance of the mean value parameter for the modified Gurland ratio

## Original statement

    Locate $t(x,y)$ in the interval between the geometric and arithmetic means, determine its position relative to the midpoint, and determine the exact distance $|t(x,y)-m|$ for all positive pairs.
    
    The Lean target uses evaluations at equally spaced points to express the two requested values. For each integer $n\ge 0$, put
    $$
    h_n=\frac{a-g}{n+1},\qquad
    T_n=g+h_n\,\#\{j\in\{1,\ldots,n+1\}\mid L<F(g+jh_n)\}.
    $$
    Establish that there is a unique $t$ in $[g,a]$ satisfying $F(t)=L$, with $g<t<a$ when $x\ne y$. Show that $t<m$, $t=m$, and $t>m$ correspond respectively to $F(m)<L$, $F(m)=L$, and $F(m)>L$. Prove $T_n\le t\le T_n+h_n$ for every $n\ge 0$. The two exact values in this encoding are $\lim_{n\to\infty}T_n=t$ and $\lim_{n\to\infty}|T_n-m|=|t-m|$.

## Source or original work

    Halina Wiśniewska, Some inequalities for Gurland’s ratio of the gamma functions, 2025. Section Two, Open Problem Three, page five.

## Definitions and assumptions

    Let $x,y$ be arbitrary positive real numbers. Write $g=\sqrt{xy}$, $a=(x+y)/2$, and $m=(g+a)/2$ for the geometric mean, the arithmetic mean, and their midpoint, respectively. The modified Gurland ratio and the Hurwitz zeta value used in the paper are
    $$
    G^\star(x,y)=\frac{\Gamma(1+x)\Gamma(1+y)}{\Gamma(1+a)^2},
    \qquad
    \zeta(2,1+u)=\sum_{k=0}^{\infty}\frac{1}{(k+1+u)^2}\quad(u>0).
    $$
    Set $L=\log G^\star(x,y)$ and $F(u)=((x-y)/2)^2\zeta(2,1+u)$. The parameter $t=t(x,y)$ from Corollary Three satisfies $F(t)=L$. When $x\ne y$, the interval in the question is $(g,a)$. When $x=y$, the interval from the proof of the corollary is the singleton $[g,a]=\{x\}$. This fixes $t=x$ and gives distance zero on the diagonal.
