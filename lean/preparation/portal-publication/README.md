# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Prescribed three-quarters circulant digraphs of every positive even sector diameter

## Original statement

    Dalfó, Fiol, and Reyes conjecture that for every positive even integer $k$, the digraph $TQ(N,1,b)$ specified below has sector diameter exactly $k$.
    
    - If $k=4s$ for an integer $s\ge 1$, take $N=18s^2+11s+1$ and $b=18s^2+5s-1$.
    - If $k=4s+2$ for an integer $s\ge 0$, take $N=18s^2+29s+11$ and $b=18s^2+23s+7$.
    
    Equivalently, every residue is reachable from $0$ within $k$ admissible steps and some residue is unreachable within $k-1$ admissible steps.

## Source or original work

    C. Dalfó, M. A. Fiol, and M. A. Reyes. A note on three-quarters circulant digraphs. arXiv 2609.33718v1 (2026). Section 2, page 9, the existence assertion of Conjecture 2.3 through both parameter formulas.

## Definitions and assumptions

    The vertices of $TQ(N,a,b)$ are the residues in $\mathbb{Z}/N\mathbb{Z}$. Each vertex $x$ has arcs to $x+a$ and $x+b$ for distinct step representatives $1\le a,b\le N-1$. The sector distance $d(x,y)$ is the minimum $m+n$ over nonnegative integers $m,n$ satisfying at least one of the three congruences
    $$
    y-x\equiv ma+nb,\qquad y-x\equiv -ma+nb,\qquad y-x\equiv ma-nb\pmod N.
    $$
    All three congruences are modulo $N$. The sector diameter is $\max_{x,y\in\mathbb{Z}/N\mathbb{Z}}d(x,y)=\max_{z\in\mathbb{Z}/N\mathbb{Z}}d(0,z)$. Here $a=1$ guarantees $\gcd(N,a,b)=1$, and the prescribed steps satisfy $1<b<N$.
