# Theorem 4.1 · Risk Approximation

[`TMO.risk_approximation`](../../TMO/RiskApproximation.lean#L37) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: risk approximation`

Fix $0<\eta\le1$ and assume [`BiasRates`](../MODEL.md#rates). For all sufficiently large $n,d$,

$$
\sup_{\delta\in\Delta_{n,d}(\eta)}
\left|R_{n,d}(\delta)-\frac{|B_{n,d}(\delta)|}{V_n}\right|
\lesssim \mathcal V_{n,d}(s,\eta).
$$

The [bias–variance inequality](../../TMO/Model/Risk.lean) ([ELU P15](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P15-root-mean-square.md)) bounds the error at each threshold by the sum of the relative bias error in [Lemma 4.2](BiasApproximation.md) and the relative standard deviation in [Lemma 4.3](StandardDeviationBound.md). Both bounds are uniform on the nonempty ray from [Lemma 4.1(i)](Reparametrization.md).

**Example** [Independent observations](../../examples/Independent.lean)
