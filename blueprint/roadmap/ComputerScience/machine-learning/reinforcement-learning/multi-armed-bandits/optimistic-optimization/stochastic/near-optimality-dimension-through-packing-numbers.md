# Near-optimality dimension through packing numbers

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$ and $f \colon \mathcal X \to \mathbb{R}$ a
function bounded above, with $f^* = \sup_{\mathcal X} f$ and, for $\varepsilon > 0$,
$\mathcal X_\varepsilon = \{x \in \mathcal X : f(x) \ge f^* - \varepsilon\}$. For $c > 0$, the *$c$-near-optimality
dimension* of $f$ with respect to $\ell$ is

$$
d = \max\Big\{0, \ \limsup_{\varepsilon \to 0^+} \frac{\log N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)}{\log(1/\varepsilon)}\Big\}
  \in [0, \infty],
$$

where $N$ is the [packing number](packing-number.md), the lim sup is taken in the extended reals over
$0 < \varepsilon < 1$, $\log 0 = -\infty$ and $\log \infty = \infty$.

If $d < \infty$, then for every real $d' > d$ there is $\varepsilon_{d'} \in (0, 1)$ such that
$N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) \le \varepsilon^{-d'}$ for every $0 < \varepsilon \le \varepsilon_{d'}$;
this is the form in which the dimension is used.

This dimension differs from the [near-optimality dimension](../near-optimality-dimension.md) of the deterministic case:
it counts balls contained in $\mathcal X_{c\varepsilon}$ rather than centered in it, and it takes the growth rate of
that count instead of a pair $(d, C)$. When $\ell$ is a semi-metric, $f$ attains its maximum and $(d_0, C)$ satisfy the $1/c$-near-optimality
condition up to $\varepsilon_0$, the centers of balls $B(x_j, \varepsilon)$ that are pairwise disjoint and contained in
$\mathcal X_{c\varepsilon}$ form a set of $c\varepsilon$-optimal points whose balls of radius
$(1/c) \cdot c\varepsilon$ are pairwise disjoint, so $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) \le C (c\varepsilon)^{-d_0}$
for $c\varepsilon \le \varepsilon_0$, and the $c$-near-optimality dimension here is at most $d_0$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.2, Definition 5 and Example 3, and the
  second step of the proof of Theorem 6 (Appendix A.1).

## Depends on

- [Dissimilarity](dissimilarity.md)
- [Packing number](packing-number.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
