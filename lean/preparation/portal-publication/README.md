# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hereditary homotopy types for categorical products of bipartite graphs with paths

## Original statement

    Let $G$ be a finite simple bipartite graph in $\mathcal{W}$. For every positive integer $n$, does the categorical product $G\times P_n$ also belong to $\mathcal{W}$?
    
    Equivalently, for every such $G$, every $n\ge 1$, and every vertex subset $S\subseteq V(G)\times V(P_n)$, does the independence complex of $(G\times P_n)[S]$ have one of the homotopy types in property $P$ below?

## Source or original work

    Andrés Carnero Bravo posed this question in On independence complexes of graph products, Question Thirteen in Section Three, printed page five.

## Definitions and assumptions

    Bipartite means that the vertex set can be partitioned into two independent sets. The path $P_n$ has vertices $1,\ldots,n$, with consecutive vertices adjacent. The categorical product has vertex set $V(G)\times V(P_n)$ and adjacency
    $$
    (x,i)\sim_{G\times P_n}(y,j)
    \quad\Longleftrightarrow\quad
    x\sim_G y \;\text{and}\; |i-j|=1.
    $$
    
    For a finite simple graph $H$, write $I(H)$ for the geometric realization of the simplicial complex whose faces are the independent vertex sets of $H$. The graph $H$ has property $P$ if $I(H)$ is contractible, homotopy equivalent to a wedge of spheres, or homotopy equivalent to a disjoint union of wedges of spheres. The wedges are formed by identifying chosen basepoints and may include zero-dimensional spheres. An empty wedge is a point. The disjoint union may have zero summands, giving the empty realization for the graph with no vertices.
    
    Write $H[S]$ for the subgraph induced by $S$. The class $\mathcal{W}$ consists of the graphs $H$ for which $H[S]$ has property $P$ for every $S\subseteq V(H)$, including the empty set.
