# Loss of StoSOO for exponentially decreasing diameters

Assume the hypotheses of the [loss of StoSOO](loss-of-stosoo.md) with $d = 0$: a
[hierarchical partition](../hierarchical-partition.md) of $\mathcal X$ with branching factor $K$,
[noisy evaluations](noisy-evaluations.md) with rewards in $[0, 1]$ and mean-payoff function $f$, a
[semi-metric](../semi-metric.md) $\ell$ for which $f$ is [locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md)
$x^*$, a function $w$ that [bounds the diameters of the cells](../bounded-diameters.md), cells
[well shaped](../well-shaped-cells.md) for $\ell$ and $w$ with constant $\nu > 0$, and $C > 0$ such that $0$ and $C$
satisfy the [$\nu/3$-near-optimality condition up to $3w(0)$](../near-optimality-dimension.md) for $f$. Assume moreover
that $w(h) = c\gamma^h$ for every $h \ge 0$, with $c > 0$ and $0 < \gamma < 1$. Let $k \ge 1$ and $n \ge k + 1$ be
integers, let $H$ be the integer part of $(n/k)^{1/2}$, that is $H \le (n/k)^{1/2} < H + 1$, and assume $k \ge 4KH$.
Let $\delta \in (0, 1)$ and $\varepsilon = (\log(nk/\delta)/(2k))^{1/2}$. Then, for [StoSOO](stosoo.md) with budget
$n$, $k$ evaluations per node, maximal depth $H$ and confidence level $\delta$:

- with probability at least $1 - 2\delta$, the [loss](../loss.md) satisfies
  $$
  r_n \le \Big(2 + \frac{2(KH)^{1/2}}{\gamma}\Big)\varepsilon + c\gamma^{(n/k)^{1/2}/(4C) - 2};
  $$
- $\mathbb E[r_n] \le \big(2 + 2(KH)^{1/2}/\gamma\big)\varepsilon + c\gamma^{(n/k)^{1/2}/(4C) - 2} + 2\delta$;
- in particular, if $k$ is the smallest integer with $k \ge n/(\log n)^3$ and $\delta = n^{-1/2}$ (and still
  $n \ge k + 1$ and $k \ge 4KH$), then
  $$
  \mathbb E[r_n] \le \Big(\frac{5}{4}\Big)^{1/2}\Big(2 + \frac{2K^{1/2}(\log n)^{3/4}}{\gamma}\Big)\frac{(\log n)^2}{n^{1/2}}
    + c\gamma^{(\log n)^{3/2}/(4 \cdot 2^{1/2} C) - 2} + \frac{2}{n^{1/2}},
  $$
  whose first term dominates for large $n$: the expected loss is at most a constant times
  $K^{1/2}(\log n)^{11/4} n^{-1/2}$.

The powers are real powers. Neither $\ell$, nor $w$, nor $C$ is used by the algorithm.

The 2013 paper states, with $H = (n/k)^{1/2}$, $\mathbb E[r_n] \le (2 + 1/\gamma)\varepsilon +
c\gamma^{(n/k)^{1/2}\min(0.5/C, 1) - 2} + 2\delta$ (Corollary 1) and $\mathbb E[r_n] = O((\log n)^2 n^{-1/2})$ for
$k = n/(\log n)^3$ and $\delta = n^{-1/2}$ (Corollary 2). The monograph's Theorem 4.7 states the same rate with the
depth function $(t/k)^{1/2}$ and the constant $(2 + 1/\gamma)$, which its proof does not give, as it gives
$2(1 + 1/\gamma)$ and the exponent $-2$ in place of $-1$. These results rest on a loss bound that is not established
(see the [loss of StoSOO](loss-of-stosoo.md)). The bounds above follow from the corrected bound. They keep $d = 0$,
$w(h) = c\gamma^h$, $H$ of order $(n/k)^{1/2}$ and the choices of $k$ and $\delta$, and change the factor in front of
$\varepsilon$ to $2 + 2(KH)^{1/2}/\gamma$ and the exponent factor to $1/(4C)$, under $k \ge 4KH$. The rate becomes
$(\log n)^{11/4} n^{-1/2}$ in place of $(\log n)^2 n^{-1/2}$, still of order $n^{-1/2}$ up to logarithmic factors.

## Proof

- *Constants.* The near-optimality condition applied to $\{x^*\}$ gives $C \ge 1$. With $d = 0$,
  $(w(l) + 2\varepsilon)^{0} = 1$, so $h(n)$ is the smallest $h$ with $4CkH(h + 1) \ge n$, and
  $h(n) - 1 \ge n/(4CkH) - 2$. As $0 < H \le (n/k)^{1/2}$ and $(n/k)^{1/2} \cdot (n/k)^{1/2} = n/k$,
  $n/(kH) \ge (n/k)^{1/2}$, so $h(n) - 1 \ge e$, where $e = (n/k)^{1/2}/(4C) - 2$. Also $H \ge (n/k)^{1/2} - 1 \ge e$.
- *Two cases for $m = \min(h(n) - 1, h_\varepsilon, H)$.* $h_\varepsilon$ is finite, as $\gamma^h$ tends to $0$.
  - If $m = h_\varepsilon$, then $w(\max\{0, m\}) = c\gamma^{h_\varepsilon} = c\gamma^{h_\varepsilon + 1}/\gamma <
    2\varepsilon (KH)^{1/2}/\gamma$, by the definition of $h_\varepsilon$.
  - Otherwise $m \ge e$ and $\max\{0, m\} \ge e$, so $w(\max\{0, m\}) = c\gamma^{\max\{0, m\}} \le c\gamma^{e}$, as
    $0 < \gamma < 1$, writing $\gamma^h$ as a real power.
  In both cases $w(\max\{0, m\}) \le 2\varepsilon (KH)^{1/2}/\gamma + c\gamma^{e}$, and the loss of StoSOO gives the
  first bound.
- *Expectation.* Rewards lie in $[0, 1]$, so $f$ takes values in $[0, 1]$ and $r_n \le 1$. The expectation is then at
  most the first bound plus the probability, at most $2\delta$, that it fails.
- *The choice $k = \lceil n/(\log n)^3 \rceil$, $\delta = n^{-1/2}$.* As $k \ge 4KH \ge 4$, $n/(\log n)^3 > 3$, and
  $n \ge k + 1 \ge 2$.
  - Then $k \le n$, $nk/\delta \le n^{5/2}$ and $\log(nk/\delta) \le \log(n^{5/2}) = (5/2)\log n$, as the logarithm
    is monotone on $(0, \infty)$. With $k \ge n/(\log n)^3$, this
    gives $\varepsilon \le (5/4)^{1/2}(\log n)^2 n^{-1/2}$.
  - Also $k \le 2n/(\log n)^3$, so $(\log n)^{3/2}/2^{1/2} \le (n/k)^{1/2} \le (\log n)^{3/2}$. Hence
    $(KH)^{1/2} \le K^{1/2}(\log n)^{3/4}$ and $e \ge (\log n)^{3/2}/(4 \cdot 2^{1/2} C) - 2$.

## Sources

- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Corollaries 1 and 2 and their proofs.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2.1, Theorem 4.7 and its proof.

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
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Every nonempty set of natural numbers has a least element](../../../../../../Order/ordered-sets/well-ordering-naturals.md)

## Proof depends on

- [Loss of StoSOO](loss-of-stosoo.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Sum over the empty range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md)
- [Last term of a sum over a range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Real power with exponent zero](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-zero.md)
- [Real power with a natural exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-nat-cast.md)
- [Real power with exponent one](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-one.md)
- [Real power of a product](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/mul-rpow.md)
- [Real power with a product exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-mul.md)
- [Real powers of a positive number are positive](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-pos-of-pos.md)
- [Monotonicity of real powers in the base](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow.md)
- [Real powers of a base at most one decrease with the exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow-of-exponent-ge.md)
- [The real logarithm is monotone](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log-le-log.md)
- [Logarithm of a real power](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/log-rpow.md)
