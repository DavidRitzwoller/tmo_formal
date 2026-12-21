# Proof dependencies

[Results](RESULTS.md) · [Model](MODEL.md) · [Source guide](../TMO/README.md)

| Result | Main inputs | Lean sources |
|---|---|---|
| [Lemma 4.1](proofs/Reparametrization.md) | Conditional Gaussian representation, continuity, null-pair moderate deviations | [ScreeningContinuity](../TMO/Reparametrization/ScreeningContinuity.lean) · [Inversion](../TMO/Reparametrization/ModerateDeviations/Inversion.lean) |
| [Lemma 4.2](proofs/BiasApproximation.md) | Exact bias decomposition, Gaussian approximation and a feasible-screen correction | [BiasReduction](../TMO/Bias/Decomposition/BiasReduction.lean) · [FeasibleCorrection](../TMO/Bias/Residualization/FeasibleCorrection.lean) |
| [Lemma 4.3](proofs/StandardDeviationBound.md) | Population variance, conditional mean comparison, four covariance classes | [ConditionalVarianceBound](../TMO/Variance/ConditionalVariance/ConditionalVarianceBound.lean) · [VarianceNormalization](../TMO/Variance/VarianceNormalization.lean) |
| [Theorem 4.1](proofs/RiskApproximation.md) | Lemmas 4.2 and 4.3, finite bias–variance inequality | [RiskApproximation](../TMO/RiskApproximation.lean) |
| [Theorem 4.2](proofs/MinimaxOptimality.md) | Two-prior test, Lemma 4.1(ii), uniform bias bound | [MinimaxLower](../TMO/Minimax/LowerBound/MinimaxLower.lean) · [MinimaxEnvelope](../TMO/Minimax/UpperBound/MinimaxEnvelope.lean) |
| [Theorem 5.1](proofs/ConsistentRegretMinimization.md) | Lemmas 4.1(ii) and 4.2, conditional mean bound from Lemma 4.3, block comparisons and grid calibration | [BankBounds](../TMO/Regret/Calibration/BankBounds.lean) · [RegretReduction](../TMO/Regret/Calibration/RegretReduction.lean) |
| [Theorem 5.2](proofs/EndpointEstimationConsistency.md) | Lemma 4.1(ii), the empirical distribution, its quartiles and the pilot | [EndpointQuartiles](../TMO/Endpoint/EndpointQuartiles.lean) · [EndpointEstimationConsistency](../TMO/EndpointEstimationConsistency.lean) |

## Shared arguments

| Source | Use |
|---|---|
| [Model](../TMO/Model) | Estimator, target, thresholds and joint limits |
| [Gaussian representations](../TMO/Shared/GaussianRepresentation) | Centered and population oracles, projection identity for Section 5 |
| [Covariance bounds](../TMO/Shared/Covariance) | Centering, auxiliary covariance blocks and pairwise scales |
| [Projection estimates](../TMO/Shared/Projection) | Moments of the regression correction, including products weighted by the primary outcome |
| [Screening laws](../TMO/Shared/Screening) | Selection probabilities conditional on the primary vector |
| [Pair sums](../TMO/Shared/PairSums) | Repeated indices, excluded completions and interaction weights in Lemma 4.3 and Theorem 5.1 |
