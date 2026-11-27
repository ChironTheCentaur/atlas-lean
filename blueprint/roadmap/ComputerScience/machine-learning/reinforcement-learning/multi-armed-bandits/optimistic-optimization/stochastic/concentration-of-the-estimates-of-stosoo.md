# Concentration of the estimates of StoSOO

Consider a run of [StoSOO](stosoo.md) with budget $n$, $k$ evaluations per node and confidence level
$\delta \in (0, 1)$, in the model of [noisy evaluations](noisy-evaluations.md) with mean-payoff function $f$. For a
node $(h, i)$ evaluated at least $u \ge 1$ times during the run, let $\hat\mu_{h,i}^{(u)}$ be the average of the
rewards of its first $u$ evaluations, and let $\xi$ be the event that

$$
\big|\hat\mu_{h,i}^{(u)} - f(x_{h,i})\big| \le \Big(\frac{\log(nk/\delta)}{2u}\Big)^{1/2}
$$

for every node $(h, i)$ and every $u \ge 1$ such that $(h, i)$ is evaluated at least $u$ times. Then
$\mathbb P(\xi) \ge 1 - 2\delta$.

On $\xi$, at every step of the run, $f(x_{h,i}) \le b_{h,i}$ for every node, and an expanded node satisfies
$|\hat\mu_{h,i} - f(x_{h,i})| \le \varepsilon$ with $\varepsilon = (\log(nk/\delta)/(2k))^{1/2}$. The powers $1/2$ are
real powers.

The sources state $\mathbb P(\xi) \ge 1 - \delta$. Hoeffding's inequality bounds the probability of each of the two
one-sided deviations of an average of $u$ rewards in $[0, 1]$ by $\delta/(nk)$, so the two-sided event costs
$2\delta/(nk)$ for each node and each $u$, whence $1 - 2\delta$. (With rewards in $[-1, 1]$, as the 2013 paper
assumes, the width would have to be doubled. The monograph's b-values (4.3) have the width
$(\log(n^2/\eta)/(2T))^{1/2}$, while its event (3.10) has $(\log(n^2/\eta)/T)^{1/2}$.)

## Proof

Number the distinct nodes in the order of their first evaluation: $V_1, V_2, \dots$; there are at most $n$ of them, as
each takes at least one of the $n$ evaluations. Fix $1 \le m \le n$ and let round $t$ be selected when the node
evaluated in round $t$ is $V_m$; as the node StoSOO evaluates in round $t$ is determined by the past rewards, so is this
event. The rounds selected are those of the evaluations of $V_m$, and $f(X_t) = f(x_{V_m})$ in each of them. A node is
evaluated at most $k$ times. For $1 \le u \le k$, the Hoeffding bound for the rewards of selected rounds with
$\eta = \delta/(nk) \le 1$, applied in both directions, bounds by $2\delta/(nk)$ the probability that
$V_m$ is evaluated at least $u$ times and that its first $u$ rewards violate the inequality. The complement of $\xi$
is the union of these $nk$ events, so its probability is at most $2\delta$ by the union bound.

On $\xi$, a node with $T_{h,i} \ge 1$ has $f(x_{h,i}) \le \hat\mu_{h,i} + (\log(nk/\delta)/(2T_{h,i}))^{1/2} = b_{h,i}$,
and $b_{h,i} = +\infty$ when $T_{h,i} = 0$; an expanded node has $T_{h,i} = k$.

## Sources

- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Lemma 1 and equation (6).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2.1, with the event (3.10) and Lemma 3.4.

## Depends on

- [Stochastic simultaneous optimistic optimization (StoSOO)](stosoo.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Hoeffding bound for the rewards of selected rounds](rewards-of-selected-rounds.md)
- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
