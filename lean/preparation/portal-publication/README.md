# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Connected spanning subgraphs in the eight vertex example of Weiss

## Original statement

    For a finite simple undirected graph $G$, a spanning subgraph keeps every vertex and chooses any subset of the edges. Let $s(G)$ count all such choices and $c(G)$ count those that give a connected graph. Distinct edge subsets count separately.
    
    Start with the path $a-b-c-d$ and two more vertices $p,q$. Join each of $p,q$ to all four path vertices. There is no edge $pq$.
    
    Add two vertices $x,y$ and exactly the edges $xy,ax,dx,dy,py$ to obtain $G$. Then $c(G)=2^{15}$ and $s(G)=2^{16}$.

## Source or original work

    Philip Weiss gave this graph and its counts. The numerical check in Open Math Agents by cenyejinxi records the same values.

## Definitions and assumptions

    All vertices are distinct. The empty edge set is allowed. A single vertex is connected.
