# Depth reached by StoSOO along an optimal branch

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a measurable space $\mathcal X$
with branching factor $K$, and let the function to optimize be observed through [noisy evaluations](noisy-evaluations.md)
with rewards in $[0, 1]$ and mean-payoff function $f$. Let $\ell$ be a [semi-metric](../semi-metric.md) on $\mathcal X$
for which $f$ is [locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md) $x^*$, with
$f^* = f(x^*)$, let $w$ [bound the diameters of the cells](../bounded-diameters.md), let the cells be
[well shaped](../well-shaped-cells.md) for $\ell$ and $w$ with constant $\nu > 0$, and let $d \ge 0$ and $C > 0$ satisfy
the [$\nu/3$-near-optimality condition up to $3w(0)$](../near-optimality-dimension.md) for $f$. Let $H \ge 1$,
$k \ge 4KH$ and $n \ge 1$ be integers, $\delta \in (0, 1)$ and $\varepsilon = (\log(nk/\delta)/(2k))^{1/2}$.

Consider a run of [StoSOO](stosoo.md) with budget $n$, $k$ evaluations per node, maximal depth $H$ and confidence level
$\delta$, on the event $\xi$ of the [concentration of the estimates](concentration-of-the-estimates-of-stosoo.md). For
$0 \le t \le n$, let $h^*_t$ be the largest depth of a node whose cell contains $x^*$ among the nodes expanded while at
most $t$ evaluations have been made ($h^*_t = -1$ if there is none). Then, for every integer $h$ with $1 \le h \le H$
and $w(h) \ge 2\varepsilon (KH)^{1/2}$, and every integer $t$ with $0 \le t \le n$,

$$
t > 2(k + H) + 2CkH \sum_{l=1}^{h} (3w(l))^{-d} \quad \text{implies} \quad h^*_t \ge h.
$$

The powers are real powers. The proof uses $b_{\max}$ only in its step 2, which holds as well when $b_{\max}$ is also
updated after each evaluation, as in the monograph's version.

The 2013 paper's depth lemma (Lemma 2) states that the optimal node of depth $h$ is expanded once
$(k + 1) H (|I^\varepsilon_0| + \dots + |I^\varepsilon_h|)$ evaluations have been made, where $I^\varepsilon_l$ is the
set of nodes of depth $l$ with $f(x_{l,i}) + w(l) + 2\varepsilon \ge f^*$. The monograph's Lemma 4.4, whose proof is
not given, states for its $\epsilon$-optimistic SOO that $h^*_t \ge h$ whenever
$t \ge h_{\max}(t)(|I^\epsilon_0| + \dots + |I^\epsilon_h|)$, with $I^\epsilon_l$ the nodes with
$f(x_{l,i}) + \delta(l) + \epsilon \ge f^*$, and applies it with $t$ the number of expansions. Both counts leave out
the first evaluation of every new node, whose b-value is $+\infty$, and the evaluations of nodes whose confidence width
is still large, and the 2013 lemma fails. On $[0, 1)$ with $K \ge 4$ children per cell,
the $K$-adic cells and their midpoints, $\ell(x, y) = K|x - y|$,
$f(x) = \max(0, 1 - K|x - 1/(2K)|)$ with rewards equal to $f$, $w(h) = K^{1-h}/2$, $\nu = 1$, $H = 1$ and $k$ large
enough that $\varepsilon < 1/4$, the sets $I^\varepsilon_0$ and $I^\varepsilon_1$ have one node each, so the 2013
lemma claims $2k + 2$ evaluations. Yet StoSOO evaluates the root $k$ times, each of the $K$ children once before any child a
second time, and the optimal child $k - 1$ more times, so at least $2k + K - 1$ evaluations are needed. The statement
above keeps the intent, a number of evaluations after which the optimal branch has reached depth $h$, with a constant
depth $H$. It counts every evaluation, at the scale $3w(l)$ of the $\nu/3$-near-optimality condition, and adds the
conditions $k \ge 4KH$ and $w(h) \ge 2\varepsilon (KH)^{1/2}$.

## Proof

For every $l$ let $o_l$ be the node of depth $l$ whose cell contains $x^*$; local smoothness and the bound on the
diameters give $f(x_{o_l}) \ge f^* - \ell(x_{o_l}, x^*) \ge f^* - w(l)$. On $\xi$, a node with $T \ge 1$ evaluations
has $|\hat\mu - f| \le \varepsilon (k/T)^{1/2}$ at its center. Hence:

- (a) every node has $b \ge f$ at its center ($b = +\infty$ when $T = 0$);
- (b) an expanded node, which has $T = k$, has $f \ge b - 2\varepsilon$ at its center;
- (c) a node with $T \ge 1$ has $b \le f + 2\varepsilon (k/T)^{1/2}$ at its center.

1. The first $k$ sweeps evaluate the root and the next one expands it, as the tree has depth $0$ when they start.
   Every later sweep acts on at most one leaf of each depth $1, \dots, H$, so it makes at most $H$ evaluations.
2. (A good action in each sweep.) Consider a sweep that starts after the root has been expanded, when the deepest
   expanded node whose cell contains $x^*$ has depth $g - 1$, with $g \le H$. Then $o_g$ is a leaf and the tree has
   depth at least $g$. The sweep visits depth $g$, unless it stops because $t = n$, and $o_g$ is still a leaf when it
   does. The leaf $(g, i)$ it selects there has $b_{g,i} \ge b_{o_g} \ge f(x_{o_g}) \ge f^* - w(g)$, by (a). If
   $b_{g,i} \ge b_{\max}$, the sweep acts on $(g, i)$. Otherwise, $b_{\max} > f^* - w(g)$ was set earlier in the sweep
   by the expansion of a node $(l, j)$ with $1 \le l < g$ and $b_{l,j} = b_{\max}$. In both cases the sweep acts on a
   node $(l, j)$ with $1 \le l \le g$ and $b_{l,j} \ge f^* - w(g) \ge f^* - w(l)$ at that moment, as $w$ is
   nonincreasing; call this action good.
3. (Counting good actions.) Fix $h$ and $t$ as in the statement, and count the good actions on nodes of depth
   $1 \le l \le h$ that are taken while at most $t$ evaluations have been made. For $l \le h$,
   $w(l) \ge w(h) \ge 2\varepsilon$, so $w(l) + 2\varepsilon \le 3w(l)$.
   - A good expansion of $(l, j)$ gives $f(x_{l,j}) \ge f^* - w(l) - 2\varepsilon \ge f^* - 3w(l)$ by (b), and a node
     is expanded at most once.
   - A good evaluation of a node not yet evaluated happens at most once per node. The nodes of depth at least $1$ are
     the children of expanded nodes, at most $K$ per expansion, and each expanded node has taken $k$ of the first $t$
     evaluations. So there are at most $Kt/k$ such nodes.
   - A good evaluation of $(l, j)$ after $T$ evaluations, $1 \le T \le k - 1$, needs
     $2\varepsilon (k/T)^{1/2} \ge f^* - w(l) - f(x_{l,j})$, by (c).
     - If $f(x_{l,j}) \ge f^* - 3w(l)$, there are at most $k - 1$ such evaluations.
     - Otherwise $f^* - w(l) - f(x_{l,j}) > 2w(l)$, so $T < \varepsilon^2 k / w(l)^2 \le \varepsilon^2 k / w(h)^2$,
       and there are fewer than $\varepsilon^2 k / w(h)^2$ such evaluations.

   The nodes of depth $l$ with $f(x_{l,j}) \ge f^* - 3w(l)$ have distinct centers in $\mathcal X_{3w(l)}$ whose balls
   $B_\ell(x_{l,j}, \nu w(l))$, of radius $(\nu/3) \cdot 3w(l)$, lie in their cells and are pairwise disjoint. As
   $0 < 3w(l) \le 3w(0)$, the $\nu/3$-near-optimality condition bounds their number by $C (3w(l))^{-d}$. So there
   are at most
   $$
   A = kC \sum_{l=1}^{h} (3w(l))^{-d} + \frac{Kt}{k}\Big(1 + \frac{\varepsilon^2 k}{w(h)^2}\Big)
   $$
   good actions.
4. Suppose $h^*_t < h$. Let $S$ be the number of sweeps that start after the root's expansion and in which some of
   the first $t$ evaluations take place. All of them but the last are over before the $t$-th evaluation, and during
   each of them the deepest expanded node whose cell contains $x^*$ has depth at most $h^*_t \le h - 1$. By 2, each of
   them contains a good action on a node of depth at most $h$, taken while fewer than $t$ evaluations have been made,
   and distinct sweeps give distinct actions. So $S - 1 \le A$, and by 1, $t \le k + HS \le k + H + HA$. As
   $k \ge 4KH$ and $w(h) \ge 2\varepsilon (KH)^{1/2}$, we have $HK/k \le 1/4$ and $HK\varepsilon^2/w(h)^2 \le 1/4$,
   so $HA \le CkH \sum_{l=1}^{h} (3w(l))^{-d} + t/2$. Hence $t \le 2(k + H) + 2CkH \sum_{l=1}^{h} (3w(l))^{-d}$,
   which contradicts the hypothesis.

## Sources

- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Definition 2, Lemma 2 and its proof, and Lemma 3.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2.1, Lemmas 4.4 and 4.5.

## Depends on

- [Hierarchical partition](../hierarchical-partition.md)
- [Semi-metric](../semi-metric.md)
- [Local smoothness around a maximizer](../local-smoothness-around-a-maximizer.md)
- [Bounded diameters of the cells](../bounded-diameters.md)
- [Well-shaped cells](../well-shaped-cells.md)
- [Near-optimality dimension](../near-optimality-dimension.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Stochastic simultaneous optimistic optimization (StoSOO)](stosoo.md)
- [Concentration of the estimates of StoSOO](concentration-of-the-estimates-of-stosoo.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Cardinality of a finite set](../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Counting through a map that is injective on a finite set](../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md)
- [Cardinality of a union of two finite sets](../../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-union-le.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Multiplying a finite sum by a constant](../../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
