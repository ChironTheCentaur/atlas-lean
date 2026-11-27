# Loss of StoSOO

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a measurable space $\mathcal X$
with branching factor $K$, and let the function to optimize be observed through [noisy evaluations](noisy-evaluations.md)
with rewards in $[0, 1]$ and mean-payoff function $f$. Let $\ell$ be a [semi-metric](../semi-metric.md) on $\mathcal X$
for which $f$ is [locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md) $x^*$, with
$f^* = f(x^*)$, let $w$ [bound the diameters of the cells](../bounded-diameters.md), let the cells be
[well shaped](../well-shaped-cells.md) for $\ell$ and $w$ with constant $\nu > 0$, and let $d \ge 0$ and $C > 0$ satisfy
the [$\nu/3$-near-optimality condition up to $3w(0)$](../near-optimality-dimension.md) for $f$. Let $H \ge 1$,
$k \ge 4KH$ and $n \ge k + 1$ be integers, $\delta \in (0, 1)$ and $\varepsilon = (\log(nk/\delta)/(2k))^{1/2}$. Let
$h(n)$ be the smallest integer $h \ge 0$ such that

$$
4CkH \sum_{l=0}^{h} (w(l) + 2\varepsilon)^{-d} \ge n,
$$

which exists since $(w(l) + 2\varepsilon)^{-d} \ge (w(0) + 2\varepsilon)^{-d} > 0$ for every $l$. Let $h_\varepsilon$
be the smallest integer $h \ge 0$ with $w(h + 1) < 2\varepsilon (KH)^{1/2}$, and $h_\varepsilon = \infty$ if there is
none. Then, for [StoSOO](stosoo.md) with budget $n$, $k$ evaluations per node, maximal depth $H$ and confidence level
$\delta$, with probability at least $1 - 2\delta$ the returned point $x(n)$ has [loss](../loss.md)

$$
r_n = f^* - f(x(n)) \le 2\varepsilon + w\big(\max\{0, \min(h(n) - 1, h_\varepsilon, H)\}\big).
$$

The powers are real powers. The bound holds for every tie-breaking rule, and for both updates of $b_{\max}$ (see the
[depth reached by StoSOO](depth-reached-by-stosoo.md)). StoSOO uses neither $\ell$ nor $w$, so the bound holds for
every semi-metric and every $w$, $\nu$, $d$ and $C$ that satisfy the hypotheses. A run with budget $n$ exists only if
$n \le k(1 + K + \dots + K^H)$.

The 2013 paper (Theorem 1) states that, with probability at least $1 - \delta$,
$r_n \le 2\varepsilon + w(\min(h(n) - 1, h_\varepsilon, H))$. There $h(n)$ is defined by
$C(k + 1)H \sum_{l=0}^{h} (w(l) + 2\varepsilon)^{-d} \ge n$ and $h_\varepsilon$ by $w(h + 1) < \varepsilon$, and the
algorithm returns the best node of the deepest expanded depth. The monograph (Theorem 4.6) states the analogous bound
for its version, with a depth function. These statements are not established, for three reasons:

- their depth lemma fails (see the [depth reached by StoSOO](depth-reached-by-stosoo.md));
- with the 2013 output, the step $f(x_{h,j}) \ge f(x_{h^*_n, i^*}) - 2\varepsilon$ of the proof fails. On $[0, 1)$ with
  $K = 4$, the quaternary cells and their midpoints, $\ell(x, y) = 16|x - y|$, $w(h) = 8 \cdot 4^{-h}$, $\nu = 1$, and
  $f(x) = \max(1 - 16|x - 1/32|, g(x))$, where $g$ is $9/10$, $1/5$, $19/20$, $11/50$ and $3/10$ at $1/2$, $1/8$,
  $3/8$, $5/8$ and $9/32$ and $0$ elsewhere, with rewards equal to $f$, $k = 400$, $\delta = 1/2$, $H = 2$ and
  $n = 1877$, the 2013 algorithm returns $9/32$, of value $3/10$, while the root, of value $9/10$, is the deepest
  expanded node whose cell contains $x^* = 1/32$;
- the probability is $1 - 2\delta$ (see the
  [concentration of the estimates](concentration-of-the-estimates-of-stosoo.md)).

The statement above keeps the form of the published bound. It changes the following: the returned point is the best
expanded node, as in the monograph; the depth is a constant $H$; $C(k + 1)H$ becomes $4CkH$, and $\varepsilon$ becomes
$2\varepsilon (KH)^{1/2}$ in the definition of $h_\varepsilon$; it adds $k \ge 4KH$ and $n \ge k + 1$; the probability
is $1 - 2\delta$; the near-optimality condition is the local one, up to $3w(0)$; and $\max\{0, \cdot\}$ replaces
$w(-1)$ when $h(n) = 0$.

## Proof

By the concentration of the estimates, the event $\xi$ has probability at least $1 - 2\delta$; work on $\xi$.

- Every expanded node $(h, i)$ has $k$ evaluations, so
  $f(x(n)) \ge \hat\mu(x(n)) - \varepsilon \ge \hat\mu_{h,i} - \varepsilon \ge f(x_{h,i}) - 2\varepsilon$.
- For the node $o_l$ of depth $l$ whose cell contains $x^*$, local smoothness and the bound on the diameters give
  $f(x_{o_l}) \ge f^* - w(l)$.
- Let $\bar h = \max\{0, \min(h(n) - 1, h_\varepsilon, H)\}$. As $n \ge k + 1$, the root is expanded, which proves the
  bound when $\bar h = 0$.

Let $\bar h \ge 1$.

- *Bounds on $w$.* We have $1 \le \bar h \le H$, and $\bar h \le h_\varepsilon$ gives $w(\bar h) \ge 2\varepsilon (KH)^{1/2}$.
  So, for $l \le \bar h$, $w(l) \ge 2\varepsilon$ and $w(l) + 2\varepsilon \le 3w(l) \le 3w(0)$.
- *Two comparisons.* The near-optimality condition at the scale $w(0) + 2\varepsilon$, applied to the set $\{x^*\}$,
  gives $1 \le C(w(0) + 2\varepsilon)^{-d}$. As $d \ge 0$, $(3w(l))^{-d} \le (w(l) + 2\varepsilon)^{-d}$.
- *The count.* With $k + H \le 2kH$ and the minimality of $h(n)$,
  $$
  2(k + H) + 2CkH \sum_{l=1}^{\bar h} (3w(l))^{-d}
    \le 4CkH (w(0) + 2\varepsilon)^{-d} + 4CkH \sum_{l=1}^{\bar h} (w(l) + 2\varepsilon)^{-d}
    = 4CkH \sum_{l=0}^{\bar h} (w(l) + 2\varepsilon)^{-d} < n.
  $$
- *Conclusion.* The depth reached by StoSOO, with $t = n$ and $h = \bar h$, shows that $o_{\bar h}$ is expanded. So
  $f(x(n)) \ge f(x_{o_{\bar h}}) - 2\varepsilon \ge f^* - w(\bar h) - 2\varepsilon$.

## Sources

- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Definitions 1–2, Lemmas 2–3, Theorem 1 and its proof.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2.1, Figure 4.8 (the returned point), Lemmas 4.4–4.5 and
  Theorem 4.6.

## Depends on

- [Hierarchical partition](../hierarchical-partition.md)
- [Semi-metric](../semi-metric.md)
- [Local smoothness around a maximizer](../local-smoothness-around-a-maximizer.md)
- [Bounded diameters of the cells](../bounded-diameters.md)
- [Well-shaped cells](../well-shaped-cells.md)
- [Near-optimality dimension](../near-optimality-dimension.md)
- [Loss of a returned point](../loss.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Stochastic simultaneous optimistic optimization (StoSOO)](stosoo.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real powers with a nonpositive exponent reverse the order](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow-of-nonpos.md)
- [Real powers of a positive number are positive](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-pos-of-pos.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Every nonempty set of natural numbers has a least element](../../../../../../Order/ordered-sets/well-ordering-naturals.md)

## Proof depends on

- [Concentration of the estimates of StoSOO](concentration-of-the-estimates-of-stosoo.md)
- [Depth reached by StoSOO along an optimal branch](depth-reached-by-stosoo.md)
- [Sum over the empty range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md)
- [Last term of a sum over a range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Termwise comparison of finite sums](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Multiplying a finite sum by a constant](../../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
