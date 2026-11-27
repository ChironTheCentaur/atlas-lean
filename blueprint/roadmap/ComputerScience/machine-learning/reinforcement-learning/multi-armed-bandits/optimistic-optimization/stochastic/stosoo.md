# Stochastic simultaneous optimistic optimization (StoSOO)

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a measurable space
$\mathcal X$ with branching factor $K$, and let the function to optimize be observed through
[noisy evaluations](noisy-evaluations.md) with rewards in $[0, 1]$. StoSOO has four parameters: the budget $n \ge 1$
(the number of evaluations), the number $k \ge 1$ of evaluations of a node before it is expanded, the maximal depth
$H \ge 0$ and a confidence level $\delta \in (0, 1)$.

StoSOO keeps an [exploration tree](../exploration-trees.md) $T$ and, for each node $(h, i)$, the number $T_{h,i}$ of
evaluations made at that node so far and, when $T_{h,i} \ge 1$, the average $\hat\mu_{h,i}$ of their rewards. Every
evaluation of the node $(h, i)$ is made at its center $x_{h,i}$. The *b-value* of a node is

$$
b_{h,i} = \hat\mu_{h,i} + \Big(\frac{\log(nk/\delta)}{2 T_{h,i}}\Big)^{1/2} \quad \text{if } T_{h,i} \ge 1, \qquad
b_{h,i} = +\infty \quad \text{if } T_{h,i} = 0.
$$

Here the power $1/2$ is a real power. StoSOO starts from $T = \{(0, 0)\}$ and the number of evaluations $t = 0$, and
repeats *sweeps* until $t = n$. A sweep does the following.

1. Set $b_{\max} = -\infty$ and $h_{\mathrm{top}} = \min(\operatorname{depth}(T), H)$, for the current $T$.
2. For $h = 0, 1, \dots, h_{\mathrm{top}}$, in this order, as long as $t < n$: if $T$ has leaves of depth $h$, choose
   one, $(h, i)$, whose current b-value is the largest among them. If $b_{h,i} \ge b_{\max}$, then: if $T_{h,i} < k$,
   evaluate the node $(h, i)$ and set $t = t + 1$; otherwise expand $(h, i)$ and set $b_{\max} = b_{h,i}$.

StoSOO returns the center $x(n)$ of an expanded node whose average $\hat\mu_{h,j}$ is the largest among all expanded
nodes. Ties are broken by a fixed rule that depends only on the past rewards, such as the smallest index;
StoSOO is then a deterministic strategy in the model of noisy evaluations, and the node it acts on at each step is
determined by the past rewards. A *run* with budget $n$ is one that performs $n$ evaluations; results on StoSOO hold
for every tie-breaking rule. A node is evaluated only while $T_{h,i} < k$, so $T_{h,i} \le k$, and an expanded node
has been evaluated exactly $k$ times and is never evaluated again. If $n \ge k + 1$, the root is expanded before the
last evaluation, so the returned point is defined. As StoSOO acts only on nodes of depth at most $H$, a run with
budget $n$ exists only if $n \le k (1 + K + \dots + K^H)$.

The algorithm above is Algorithm 1 of the 2013 paper with three changes. Two are conventions: $t$ counts the
evaluations made, so that the run stops after $n$ of them (the pseudo-code runs while $t \le n$), and, as for
[SOO](../deterministic/soo.md), the range of depths of a sweep is fixed when the sweep starts. The third is the
returned point: the 2013 algorithm returns the node of largest average among the expanded nodes of largest depth, a
choice for which the last step of the proof of its loss bound fails (see the [loss of StoSOO](loss-of-stosoo.md));
the expanded node of largest average is returned here, as in the monograph's version. As in the 2013 paper,
$b_{\max}$ is updated only when a node is expanded; the monograph's version (Figure 4.8) also updates it when it
evaluates a node, uses a depth function $t \mapsto h_{\max}(t)$ and the width $(\log(n^2/\eta)/(2T_{h,j}))^{1/2}$, and
the loss bound of StoSOO holds for both updates of $b_{\max}$.

## Sources

- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Section 3.2, equation (4) and Algorithm 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2, equation (4.3) and Figure 4.8.

## Depends on

- [Hierarchical partition](../hierarchical-partition.md)
- [Exploration trees](../exploration-trees.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
