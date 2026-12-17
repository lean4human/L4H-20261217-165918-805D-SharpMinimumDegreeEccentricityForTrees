# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp minimum of the degree-eccentricity index for trees of fixed order and maximum degree

## Original statement

    Determine the sharp lower bound by proving the recurrence below gives a lower bound for every allowed tree and is attained.
    
    Fix an integer radius $1\le R<n$. In a branch state $B_R(s,h,d,\sigma)$, $s$ is its order, $h$ is its height from its root, $d$ is the root depth measured from the center on its side, and $\sigma$ records whether the branch contains a vertex of full tree degree $\Delta$. At a root with $k$ children, take $q=k+1$ as the degree, counting the parent edge. Minimize
    $$
    q^a(R+d)^b+\sum_{i=1}^k B_R(s_i,h_i,d+1,\sigma_i)
    $$
    over $1\le q\le\Delta$, positive child sizes $s_i$ with $\sum_i s_i=s-1$, child heights $0\le h_i<h$, and flags satisfying $\sigma=[q=\Delta]\lor\bigvee_i\sigma_i$. For positive $h$, require at least one child of height $h-1$. At height zero the root has no children. A state with no admissible allocation has no value. Terms requiring such states are omitted.
    
    For diameter $2R$, use the same recurrence with $s=n$, $h=R$, $d=0$ and $\sigma=\mathrm{true}$ at the center. There is no parent edge, so $q=k$, and at least two children must have height $R-1$. For diameter $2R-1$, the candidate costs are
    $$
    B_R(s,R-1,0,\sigma)+B_R(n-s,R-1,0,\tau),\qquad 1\le s<n,\quad \sigma\lor\tau.
    $$
    Each branch root counts the center edge as its parent edge. The claimed sharp bound is the smallest of the existing even and odd candidates over all the indicated radii.

## Source or original work

    Carl Johan Casselgren and Mesfin Masre, Extremal values on the general degree-eccentricity index of trees of fixed maximum degree, Australasian Journal of Combinatorics 88(2), 2024, 212–220. Problem 3.1, lower bound.

## Definitions and assumptions

    Let $n,\Delta$ be integers with $n\ge2$, $1\le\Delta\le n-1$, and either $n=2$ or $\Delta\ge2$. Let $a,b\in\mathbb R$ satisfy $a<0$ and $b>0$. All competing graphs are finite simple trees of order $n$ with maximum degree exactly $\Delta$. Distances count edges and eccentricity is the greatest distance from the vertex to any vertex of the tree. Use the index
    $$\operatorname{DEI}_{a,b}(T)=\sum_{v\in V(T)}\deg_T(v)^a\operatorname{ecc}_T(v)^b.$$

## Source attribution

Authors: Carl Johan Casselgren, Mesfin Masre

Location: Problem 3.1, printed page 219, the lower-bound question.

Casselgren and Masre posed the lower-bound question. Poklukar explicitly identified this direction as remaining in the last paragraph of Section 7 of version one.

Previous manuscript commit: `f8689ba2731df86e4c1a82cb1e6eaedfec0f8493`

## 中文题面

证明以下递推值给出每棵可行树的下界，并存在达到该值的树。

固定整数半径 $1\le R<n$。分支状态 $B_R(s,h,d,\sigma)$ 中，$s$ 为分支顶点数，$h$ 为从分支根量起的高度，$d$ 为分支根从本侧中心量起的深度，$\sigma$ 记录该分支是否含有整树度数为 $\Delta$ 的顶点。根有 $k$ 个孩子时，计入父边得度数 $q=k+1$。取
$$
q^a(R+d)^b+\sum_{i=1}^k B_R(s_i,h_i,d+1,\sigma_i)
$$
的最小值，其中 $1\le q\le\Delta$，孩子大小 $s_i$ 为正且 $\sum_i s_i=s-1$，孩子高度满足 $0\le h_i<h$，标记满足 $\sigma=[q=\Delta]\lor\bigvee_i\sigma_i$。当 $h>0$ 时至少有一个孩子的高度为 $h-1$。高度为零的根无孩子。没有可行分配的状态无值，跳过需要这种状态的候选。

直径为 $2R$ 时，在中心用相同递推取 $s=n$、$h=R$、$d=0$ 和 $\sigma=\mathrm{true}$。中心无父边，故 $q=k$，且至少两个孩子的高度为 $R-1$。直径为 $2R-1$ 时，候选成本为
$$
B_R(s,R-1,0,\sigma)+B_R(n-s,R-1,0,\tau),\qquad 1\le s<n,\quad \sigma\lor\tau.
$$
两侧分支根均将中心边计作父边。所求尖锐下界是所给半径范围内全部有值的奇、偶候选中的最小值。
