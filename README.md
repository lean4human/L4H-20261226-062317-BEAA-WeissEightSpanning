# Connected spanning subgraphs in the eight vertex example of Weiss

## Original statement

For a finite simple undirected graph $G$, a spanning subgraph keeps every vertex and chooses any subset of the edges. Let $s(G)$ count all such choices and $c(G)$ count those that give a connected graph. Distinct edge subsets count separately.

Start with the path $a-b-c-d$ and two more vertices $p,q$. Join each of $p,q$ to all four path vertices. There is no edge $pq$.

Add two vertices $x,y$ and exactly the edges $xy,ax,dx,dy,py$ to obtain $G$. Then $c(G)=2^{15}$ and $s(G)=2^{16}$.

## Source or original work

Philip Weiss gave this graph and its counts. The numerical check in Open Math Agents by cenyejinxi records the same values.

## Definitions and assumptions

All vertices are distinct. The empty edge set is allowed. A single vertex is connected.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Can arbitrarily large graphs have exactly half their spanning subgraphs connected?

https://api.stackexchange.com/2.3/revisions/E48721E9-F6D9-463F-A721-AEE9903F45C7?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2ecc77d1b735231f1fa667 / 3 / root

SHA-256: a570a3b447c24221ddd57aa1cd4af5960948c68cada489b8f483a8e7f0f8896f

Philip Weiss, MathOverflow 516850, first revision, November 12, 2026, common path construction and the order eight example.

Question. Are there infinitely many integers $n$ for which some simple graph on $n$ vertices has exactly half of its spanning subgraphs connected?

Below are examples of such graphs:

$n=1$: The only spanning subgraph is connected.
$n=2$: A single edge has $1$ connected spanning subgraph out of $2$.
$n=3$: A triangle has $4$ out of $8$.
$n=4,5,6$: An exhaustive search gives no examples.
$n=7$: Take a triangular prism and join a new vertex to the four corners of one rectangular face. Exactly $4096$ of its $8192$ spanning subgraphs are connected.

For $n=8,9$, start with the path $a-b-c-d$ and two more vertices $p,q$, each joined to all four vertices of the path.

$n=8$: Add two vertices $x,y$ and the edges $xy,ax,dx,dy,py$. This gives $2^{15}$ out of $2^{16}$.
