# Loss of SOO for exponentially decreasing diameters

Assume the hypotheses of the [loss of SOO](loss-of-soo.md): a [hierarchical partition](../hierarchical-partition.md)
of $\mathcal X$, a [semi-metric](../semi-metric.md) $\ell$, a function $f$
[locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md) with respect to $\ell$, with maximum
$f^*$, a function $\delta$ that [bounds the diameters of the cells](../bounded-diameters.md), cells
[well shaped](../well-shaped-cells.md) for $\ell$ and $\delta$ with constant $\nu > 0$, $d \ge 0$ and $C > 0$ that
satisfy the [$\nu$-near-optimality condition up to $\delta(0)$](../near-optimality-dimension.md) for $f$, and integers
$H \ge 1$ and $n \ge 1$. Assume moreover that $\delta(h) = c \gamma^h$ for every $h \ge 0$, with $c > 0$ and
$0 < \gamma < 1$. Then every run of [SOO](soo.md) with budget $n$ and the constant depth function $h_{\max}(t) = H$
has [loss](../loss.md) $r_n$ satisfying:

- if $d > 0$,

    $$
    r_n \le \max\Big\{\Big(\frac{C}{1 - \gamma^d}\Big)^{1/d} \Big(\frac{n}{H}\Big)^{-1/d}, \ c \gamma^{H + 1}\Big\};
    $$

- if $d = 0$ and $H$ is the integer part of $\sqrt n = n^{1/2}$, that is $H \le \sqrt n < H + 1$,

    $$
    r_n \le c \gamma^{\sqrt n \min(1/C, 1) - 1}.
    $$

The powers are real powers. For $d > 0$, a depth $H$ of order $(\log n)^a$ with $a > 1$ makes the first term the
larger one for large $n$, and the loss is of order $n^{-1/d}$ up to a logarithmic factor. For $d = 0$ the loss
decreases exponentially in $\sqrt n$, without knowledge of $\ell$.

## Proof

Let $h = h(n)$, the smallest integer with $C H \sum_{l=0}^{h} \delta(l)^{-d} \ge n$. As $\delta$ is nonincreasing, the
loss of SOO gives $r_n \le \delta(\min(h, H + 1)) = \max\{c \gamma^h, c \gamma^{H + 1}\}$.

Let $d > 0$ and $g = \gamma^d$, so $0 < g < 1$. As in the proof of the
[loss of DOO for exponentially decreasing diameters](loss-of-doo-for-exponentially-decreasing-diameters.md),
$\sum_{l=0}^{h} \delta(l)^{-d} = c^{-d} \sum_{l=0}^{h} g^{-l}$ and $\sum_{l=0}^{k} g^{-l} \le \frac{1}{(1 - g) g^k}$
for every $k$, so $n \le \frac{C H}{(1 - g) (c \gamma^h)^d}$, that is
$(c \gamma^h)^d \le \frac{C}{1 - g} \cdot \big(\frac{n}{H}\big)^{-1}$. Raising both sides to the power $1/d$ gives
$c \gamma^h \le \big(\frac{C}{1 - g}\big)^{1/d} \big(\frac{n}{H}\big)^{-1/d}$, as there.

Let $d = 0$. Then $\delta(l)^{-0} = 1$ for every $l$ and $\sum_{l=0}^{h} 1 = h + 1$, as there, so $C H (h + 1) \ge n$.
As $\sqrt n \cdot \sqrt n = n$ (by $(n^{1/2})^2 = n^{(1/2) \cdot 2} = n^1$) and $0 < H \le \sqrt n$,
$\frac{n}{H} \ge \sqrt n$, so $h \ge \frac{\sqrt n}{C} - 1$. Also $H + 1 > \sqrt n$. Hence
$\min(h, H + 1) \ge \sqrt n \min(1/C, 1) - 1$, and, writing $\gamma^{\min(h, H + 1)}$ as a real power and using
$0 < \gamma \le 1$, $r_n \le c \gamma^{\min(h, H + 1)} \le c \gamma^{\sqrt n \min(1/C, 1) - 1}$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Corollary 2, whose second case, with the depth
  function $h_{\max}(t) = \sqrt t$, is the bound above for $d = 0$; here the depth is the constant $H$, the integer
  part of $\sqrt n$ (see the [loss of SOO](loss-of-soo.md) on depth functions). Its first case, for $d > 0$, carries
  the constant $c^{(d+1)/d}$ of the 2011 Corollary 1 and is not used.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.1.1, Corollary 4.3 and its proof. It derives from the weaker form
  $r_n \le \delta(\min(h(n) - 1, h_{\max}(n)))$ the bound
  $\max\{(C/(1 - \gamma^d))^{1/d} \gamma^{-1} (n / h_{\max}(n))^{-1/d}, c \gamma^{h_{\max}(n)}\}$ for $d > 0$ and the
  exponent $\sqrt n \min(1/C, 1) - 2$ for $d = 0$; the bounds above, from the loss of SOO, are smaller by a factor
  $\gamma$.

## Depends on

- [Hierarchical partition](../hierarchical-partition.md)
- [Semi-metric](../semi-metric.md)
- [Local smoothness around a maximizer](../local-smoothness-around-a-maximizer.md)
- [Bounded diameters of the cells](../bounded-diameters.md)
- [Well-shaped cells](../well-shaped-cells.md)
- [Near-optimality dimension](../near-optimality-dimension.md)
- [Loss of a returned point](../loss.md)
- [Simultaneous optimistic optimization (SOO)](soo.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Loss of SOO](loss-of-soo.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Sum over the empty range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md)
- [Last term of a sum over a range](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Multiplying a finite sum by a constant](../../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
- [Real power with exponent zero](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-zero.md)
- [Real power with a natural exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-nat-cast.md)
- [Real power with exponent one](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-one.md)
- [Real power with a negated exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-neg.md)
- [Real power of a product](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/mul-rpow.md)
- [Real power with a product exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-mul.md)
- [Real powers of a positive number are positive](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-pos-of-pos.md)
- [Real powers below one](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-lt-one.md)
- [Monotonicity of real powers in the base](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow.md)
- [Real powers of a base at most one decrease with the exponent](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow-of-exponent-ge.md)
