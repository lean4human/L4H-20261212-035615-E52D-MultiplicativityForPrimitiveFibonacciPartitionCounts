# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When minimal Fibonacci partition solutions multiply for primitive counts

## Original statement

    Characterize the finite ordered sequences of $F$-primitive integers $k_1,\ldots,k_r$, with $r\ge 1$, for which
    $$
    m_F(k_1\cdots k_r)=m_F(k_1)\times\cdots\times m_F(k_r).
    $$
    The product inside $m_F$ is ordinary integer multiplication. On the right the operation is multiplication of generating numbers in the displayed order. Repeated factors are allowed.
    
    Give a necessary and sufficient test. The Lean formulation fixes a concrete test defined by the divisor recurrence below and asks for a proof of its equivalence to the displayed equality for every such sequence.

## Source or original work

    F. V. Weinstein, Notes on Fibonacci Partitions, arXiv preprint, thirteenth version, 12 May 2018. Section Eight, third question after Theorem Eight dot Four.

## Definitions and assumptions

    Let $f_1=1$, $f_2=2$ and $f_{i+2}=f_{i+1}+f_i$ for $i\ge 1$. For a positive integer $n$, let $F(n)$ count the partitions of $n$ into distinct terms of this sequence. Let $m_F(k)$ be the least positive $n$ with $F(n)=k$. An integer $k>1$ is $F$-primitive if the indices in the Zeckendorf partition of $m_F(k)$ all have the same parity. The Zeckendorf partition uses distinct Fibonacci terms whose indices are pairwise nonconsecutive.
    
    A generating number is encoded by an ordered word of reduced fractions in $(0,1)$. Each fraction $p/q$ corresponds to its finite negative continued fraction block, with every coefficient at least two. The coefficients are obtained by taking $a=\lceil q/p\rceil$ and replacing $(p,q)$ by $(ap-q,p)$ until the numerator vanishes. Write $V(W)$ for the generating number represented by a nonempty word $W$. To compute it, start the offset at zero. For each coefficient $a$ of a block, increase the offset by $2(a-1)$ and add the Fibonacci term with index one more than the new offset. Increase the offset by one between blocks. Multiplication of generating numbers concatenates their words. For an $F$-primitive $k_i$, the word of $m_F(k_i)$ has one letter of denominator $k_i$.
    
    For the divisor test let $K=k_1\cdots k_r$. Set $W_1$ to the empty word. For each divisor $d>1$ of $K$ in increasing order, choose $W_d$ to minimize $V$ among the words obtained by appending one fraction $p/q$ to $W_{d/q}$, where $q\mid d$, $q\ge 2$, $1\le p<q$ and $\gcd(p,q)=1$. The test compares the value of the input word, obtained by concatenating the words of the $m_F(k_i)$, with $V(W_K)$. It accepts exactly when the values agree.
