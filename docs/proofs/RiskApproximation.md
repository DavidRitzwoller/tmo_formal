# Theorem 4.1 · Risk Approximation

[`TMO.risk_approximation`](../../TMO/RiskApproximation.lean#L37) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: risk approximation`

## Statement and assumptions

Fix $0<\eta\le1$ and assume `BiasRates`. The supremum over feasible thresholds of the absolute difference between relative root mean squared error and $|B_{n,d}(\delta)|/V_n$ is eventually at most a common constant times the [four-term standard deviation rate](StandardDeviationBound.md).

The argument uses the finite bias–variance inequality at a fixed threshold and then applies both uniform lemmas before taking the supremum.

## Proof

[Risk](../../TMO/Model/Risk.lean) proves the finite reduction. [Lemma 4.2](BiasApproximation.md) controls the absolute difference of the signed biases. [Lemma 4.3](StandardDeviationBound.md) bounds the difference between risk and normalized absolute bias. [Lemma 4.1(i)](Reparametrization.md) makes the set of thresholds nonempty.

### Combining the bounds

[RiskApproximation](../../TMO/RiskApproximation.lean#L37) proves `TMO.risk_approximation` by applying the bias and standard deviation bounds to the finite bias-variance inequality. The approximation is the absolute signed Gaussian bias divided by the target. The left side takes the supremum of the absolute difference over the entire threshold ray. The [independent example](../../examples/Independent.lean) evaluates both bounds for equal dimensions, an identity spatial matrix and index one. It reduces the relative absolute bias approximation to a single diagonal tail difference.

## Relation to the manuscript

The proof follows the finite reduction directly. The pointwise bound also establishes boundedness of the image before the real supremum is taken.

## Reusable ELU inputs

[Root mean squared error and bias](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P15-root-mean-square.md)

## Checked examples

[Independent](../../examples/Independent.lean)
