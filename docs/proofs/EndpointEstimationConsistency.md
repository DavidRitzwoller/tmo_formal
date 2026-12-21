# Theorem 5.2 · Endpoint Estimation Consistency

[`TMO.endpoint_estimation_consistency`](../../TMO/EndpointEstimationConsistency.lean#L63) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: threshold choice`

## Statement and assumptions

Fix $0<\eta\le1$ and assume `EndpointRates`. The measurable pilot is almost surely positive. Its ratio to $V_n$ lies between two fixed positive constants with probability tending to one. The estimated endpoint divided by the population endpoint converges to one in probability.

The empirical CDF uses every ordered pair and the diagonal. A comparison with the population Gram matrix gives the quantile limits. The proof combines the interquartile scale with the pilot logarithm, then uses [Lemma 4.1(ii)](Reparametrization.md) to return to the exact endpoint.

## Proof

The [population projection identity](../../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) is common to the two proofs in Section 5. [BlockScale](../../TMO/Shared/Covariance/BlockScale.lean) relates the two covariance scales before the null-pair comparison.

### Population score distribution

[EndpointScores](../../TMO/Endpoint/EndpointScores.lean) uses all ordered entries from the simplified estimator. The population comparison uses the original unit covariance, population centering and population regression coefficients. For a null entry, rotate the column covariance and apply the weighted product Berry–Esseen bound and the Gaussian scale comparison (ELU P169). The variance divided by the auxiliary block scale is `Model.squaredRatio`. The bound is uniform in both the pair and the cutoff.

[EndpointDistribution](../../TMO/Endpoint/EndpointDistribution.lean) proves convergence of the mean and vanishing variance of the oracle empirical CDF. Each row has at most s off-diagonal exceptions and one diagonal. Two entries are independent when all four cross covariances vanish. ELU P165 counts the possible dependent pairs of pairs.

### Removing two directions and transferring the CDF

[EndpointProjection](../../TMO/Endpoint/EndpointProjection.lean) identifies the feasible scores with the projected population scores and verifies the assumptions of ELU P166–P168. The complement of the residual projection has squared Frobenius norm two. Wick expansion in the original coordinates gives the same two coefficients as the rotated calculation in `eq: threshold choice oracle matrix second moment`. The three-term projection expansion contributes the factor nine. The resulting bound on the average squared difference has order V/d + V².

[EndpointTransfer](../../TMO/Endpoint/EndpointTransfer.lean) divides by the reference variance and uses the stated logarithmic limit. The empirical CDF comparison (ELU P164) bounds score changes by an interval around the cutoff and a squared error term. Continuity of the Gaussian CDF gives the feasible limit. [EndpointQuartiles](../../TMO/Endpoint/EndpointQuartiles.lean) uses lower inverses with weak cutoffs at both quartiles (ELU P163). The squared empirical interquartile range is divided by four times the squared upper standard normal quartile.

### Pilot and the population endpoint

[Theorem 5.2](../../TMO/EndpointEstimationConsistency.lean#L63) uses the pilot condition with fixed positive comparison constants. The pilot can use the same data. A common probability space and a measure-preserving observation map also allow extra information. The [example](../../examples/EndpointEstimationConsistency.lean) takes the identity observation map. The real logarithm and square root are total functions in Lean. The positive scale estimates and a pilot in the interval (0,1) occur with probability tending to one. [LogProductScale](../../TMO/Endpoint/LogProductScale.lean) combines the logarithm ratio in ELU P162 with the product and pullback lemmas in P170. Lemma 4.1(ii) supplies the comparison with the population endpoint itself.

The [independent example](../../examples/Independent.lean) also takes d = n and a pilot of 2/n. Its ratio to the target equals two at every sample size. The example proves endpoint consistency for every fixed positive index at most one.

## Relation to the manuscript

Wick expansion in the original coordinates gives the two coefficients in the manuscript’s rotated calculation. The observation map allows any coupling with the pilot, including an identity map on the data space.

## Reusable ELU inputs

[P45 · Normal approximation for weighted Gram entries](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P45-gaussian-gram-approximation.md) · [P162 · Log ratios under probabilistic comparison](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P162-probability-log.md) · [P163 · Gaussian interquartile fit](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P163-gaussian-iqr.md) · [P164 · Empirical CDF transfer by mean square error](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P164-empirical-transfer.md) · [P165 · Empirical distributions of sparsely dependent pairs](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P165-sparse-empirical-cdf.md) · [P167 · Gaussian Gram matrix second moment](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P167-gram-second-moment.md) · [P168 · Independent random Gram projection](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P168-independent-gram-projection.md) · [P170 · Ratios of product scales and changes of probability space](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P170-log-product-scale.md)

## Checked examples

[Independent](../../examples/Independent.lean) · [EndpointEstimationConsistency](../../examples/EndpointEstimationConsistency.lean) · [LogProductScale](../../examples/LogProductScale.lean)
