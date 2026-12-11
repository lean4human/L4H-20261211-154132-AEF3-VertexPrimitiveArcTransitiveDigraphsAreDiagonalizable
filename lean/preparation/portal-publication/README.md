# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Li, Xia, Zhou, and Zhu’s conjecture on diagonalizability of vertex-primitive arc-transitive digraphs

## Original statement

    Every finite vertex-primitive arc-transitive digraph has an adjacency matrix that is diagonalizable over $\mathbb{C}$.

## Source or original work

    Y. Li, B. Xia, S. Zhou, and W. Zhu, A solution to Babai’s problems on digraphs with non-diagonalizable adjacency matrix, Combinatorica, 2024, Conjecture Two point One. Razafimahatratra reproduces the conjecture in Section One as Conjecture One point One and refutes it in Theorem One point Two.

## Definitions and assumptions

    Let $X=(V,R)$, where $V$ is finite and $R$ is an irreflexive relation on $V$. The automorphisms of $X$ are the permutations of $V$ that preserve $R$ in both directions. Vertex primitivity means that this group acts transitively on $V$ and that its only invariant partitions are the singleton partition and the one-block partition. Arc transitivity means that this group acts transitively on the ordered pairs in $R$.
    
    The adjacency matrix $A$ is indexed by $V$, with $A_{uv}=1$ when $(u,v)\in R$ and $A_{uv}=0$ otherwise. Diagonalizability means that there exist an invertible complex matrix $P$ and a complex diagonal matrix $D$, both indexed by $V$, such that $AP=PD$.
