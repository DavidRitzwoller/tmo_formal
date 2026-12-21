# Reading the proofs

[Results](RESULTS.md) · [Model](MODEL.md) · [Verification](VERIFICATION.md)

The table follows the mathematical argument. A result can reuse an intermediate calculation without invoking the final theorem that calculation supports.

| Start here | Main inputs | Where the proof comes together |
|---|---|---|
| [Lemma 4.1](proofs/Reparametrization.md) | Conditional Gaussian representation, continuity, null-pair moderate deviations | [ScreeningContinuity](../TMO/Reparametrization/ScreeningContinuity.lean) and [Inversion](../TMO/Reparametrization/ModerateDeviations/Inversion.lean) |
| [Lemma 4.2](proofs/BiasApproximation.md) | Exact bias decomposition, Gaussian approximation and a feasible-screen correction | [BiasReduction](../TMO/Bias/Decomposition/BiasReduction.lean) and [FeasibleCorrection](../TMO/Bias/Residualization/FeasibleCorrection.lean) |
| [Lemma 4.3](proofs/StandardDeviationBound.md) | Population variance, conditional mean comparison, four covariance classes | [ConditionalVarianceBound](../TMO/Variance/ConditionalVariance/ConditionalVarianceBound.lean) and [VarianceNormalization](../TMO/Variance/VarianceNormalization.lean) |
| [Theorem 4.1](proofs/RiskApproximation.md) | Lemmas 4.2 and 4.3 and the finite bias–variance inequality | [RiskApproximation](../TMO/RiskApproximation.lean) |
| [Theorem 4.2](proofs/MinimaxOptimality.md) | A testing lower bound, then Lemma 4.1(ii) and a uniform bias envelope | [MinimaxLower](../TMO/Minimax/LowerBound/MinimaxLower.lean) and [MinimaxEnvelope](../TMO/Minimax/UpperBound/MinimaxEnvelope.lean) |
| [Theorem 5.1](proofs/ConsistentRegretMinimization.md) | Signed bias, fixed-grid calibration, population block comparison and transfer to feasible scores | [BankBounds](../TMO/Regret/Calibration/BankBounds.lean) and [RegretReduction](../TMO/Regret/Calibration/RegretReduction.lean) |
| [Theorem 5.2](proofs/EndpointEstimationConsistency.md) | Lemma 4.1(ii), the empirical distribution, its quartiles and the pilot | [EndpointQuartiles](../TMO/Endpoint/EndpointQuartiles.lean) and [EndpointEstimationConsistency](../TMO/EndpointEstimationConsistency.lean) |

## Shared constructions

- The [model](../TMO/Model) fixes the observed experiment, the estimator, the target, the threshold set and the joint limits.
- [Gaussian representations](../TMO/Shared/GaussianRepresentation) distinguish the centered oracle from the population oracle. The latter contains the projection identity used in both Section 5 proofs.
- [Covariance bounds](../TMO/Shared/Covariance) compare the centered and uncentered unit matrices, the auxiliary blocks and the pairwise scale factors.
- [Projection estimates](../TMO/Shared/Projection) control the moments of the regression correction, including products weighted by the primary column.
- [Screening laws](../TMO/Shared/Screening) give the conditional selection probability for each fixed primary vector.
- [Pair sums](../TMO/Shared/PairSums) count equal and repeated pairs, excluded completions and interaction weights in the variance and regret bounds.

Proof-specific results stay with their first substantive argument. For example, the regret proof invokes the conditional mean calculation in [Lemma 4.3](proofs/StandardDeviationBound.md). [Theorem 4.1](proofs/RiskApproximation.md) combines earlier results directly and has no separate supporting directory.

## Longer arguments

- [Conditional variance](../TMO/Variance/ConditionalVariance) uses separate estimates for [repeated indices](../TMO/Variance/ConditionalVariance/RepeatedIndices), [supported pairs](../TMO/Variance/ConditionalVariance/SupportedPairs) and [null pairs](../TMO/Variance/ConditionalVariance/NullPairs). The [clipping bounds](../TMO/Variance/ConditionalVariance/Clipping) apply across the cases.
- The [lower bound](../TMO/Minimax/LowerBound) in Theorem 4.2 uses a [matching experiment](../TMO/Minimax/MatchingExperiment) and two [priors](../TMO/Minimax/MatchingExperiment/Priors). The [upper bound](../TMO/Minimax/UpperBound) uses an endpoint and a sparse-row estimate.
- Theorem 5.1 first analyzes the [oracle bank](../TMO/Regret/OracleBank) and [the effect of changing screens](../TMO/Regret/SelectionComparison). The [feasible comparison](../TMO/Regret/FeasibleTransfer) then treats [repeated indices](../TMO/Regret/FeasibleTransfer/RepeatedIndices), [three rows](../TMO/Regret/FeasibleTransfer/ThreeRows) and [four rows](../TMO/Regret/FeasibleTransfer/FourRows). [Calibration](../TMO/Regret/Calibration) converts the bounds into the two regret conclusions.

[Previous imports and relocated ELU results](MIGRATION.md)
