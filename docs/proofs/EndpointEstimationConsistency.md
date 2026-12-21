# Theorem 5.2 · Endpoint Estimation Consistency

[`TMO.endpoint_estimation_consistency`](../../TMO/EndpointEstimationConsistency.lean#L63) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: threshold choice`

Fix $0<\eta\le1$ and assume [`EndpointRates`](../MODEL.md#rates). The measurable pilot is positive almost surely. Its ratio to $V_n$ lies between fixed positive constants with probability tending to one. The pilot may depend on the data. Then

$$
\left|\frac{\hat{\underline\delta}_{n,d}(\eta)}
{\underline\delta_{n,d}(\eta)}-1\right|\overset{p}{\to}0.
$$

## Proof

1. **Population scores.** The empirical distribution includes every ordered pair and the diagonal. For null pairs, the [weighted product approximation](../../TMO/Endpoint/EndpointScores.lean) ([ELU P45](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P45-gaussian-gram-approximation.md)) and [scale comparison](../../TMO/Shared/Covariance/BlockScale.lean) give a Gaussian limit uniformly in the pair and cutoff. Each row has at most $s+1$ exceptions. Four zero cross covariances imply independence, so [counting dependent pairs](../../TMO/Endpoint/EndpointDistribution.lean) ([ELU P165](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P165-sparse-empirical-cdf.md)) gives vanishing variance.
2. **Feasible scores.** The [population projection identity](../../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) removes two directions. A Wick expansion in the original coordinates gives an [average squared error](../../TMO/Endpoint/EndpointProjection.lean) of order $V_n/d+V_n^2$ ([ELU P167](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P167-gram-second-moment.md), [P168](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P168-independent-gram-projection.md)). After division by $v_0^{(d)}$, the error vanishes. [Transfer the empirical distribution](../../TMO/Endpoint/EndpointTransfer.lean) using [ELU P164](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P164-empirical-transfer.md).
3. **Quartiles.** The [lower empirical quartiles](../../TMO/Endpoint/EndpointQuartiles.lean) converge after normalization. Divide the squared interquartile range by four times the squared upper standard normal quartile ([ELU P163](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P163-gaussian-iqr.md)).
4. **Endpoint.** [Combine the estimated scale and pilot logarithm](../../TMO/Endpoint/LogProductScale.lean) ([ELU P162](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P162-probability-log.md), [P170](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/0703e8007fc4b5f3997ac484c9e401877b20495c/docs/results/P170-log-product-scale.md)). The observation map preserves the data law. [Lemma 4.1(ii)](Reparametrization.md) gives the ratio to the population endpoint.

**Examples** [Independent](../../examples/Independent.lean) · [EndpointEstimationConsistency](../../examples/EndpointEstimationConsistency.lean) · [LogProductScale](../../examples/LogProductScale.lean)
