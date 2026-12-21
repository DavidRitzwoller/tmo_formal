# Guide to the Lean files

Each of the seven Lean files here states and proves a main result. Its proof guide follows the manuscript. The folders below group the supporting arguments. See the [dependency map](../docs/DEPENDENCIES.md) for the links between results and [import changes](../docs/MIGRATION.md) for earlier file names.

| Result and proof guide | Lean file | Supporting arguments |
|---|---|---|
| [Lemma 4.1](../docs/proofs/Reparametrization.md) | [Reparametrization](Reparametrization.lean) | [Continuity](Reparametrization), [projection stability](Reparametrization/ProjectionStability) and [moderate deviations](Reparametrization/ModerateDeviations) |
| [Lemma 4.2](../docs/proofs/BiasApproximation.md) | [Bias approximation](BiasApproximation.lean) | [Bias](Bias), [decomposition](Bias/Decomposition), [oracle comparison](Bias/Oracle), [rare pairs](Bias/RarePairs) and [residualization](Bias/Residualization) |
| [Lemma 4.3](../docs/proofs/StandardDeviationBound.md) | [Standard deviation bound](StandardDeviationBound.lean) | [Variance reduction](Variance), [population oracle](Variance/PopulationOracle), [conditional mean](Variance/ConditionalMean) and [conditional variance](Variance/ConditionalVariance) |
| [Theorem 4.1](../docs/proofs/RiskApproximation.md) | [Risk approximation](RiskApproximation.lean) | Combines Lemmas 4.2 and 4.3 directly |
| [Theorem 4.2](../docs/proofs/MinimaxOptimality.md) | [Minimax optimality](MinimaxOptimality.lean) | [Minimax risk](Minimax), [lower bound](Minimax/LowerBound), [matching experiment](Minimax/MatchingExperiment), [coefficients](Minimax/MatchingExperiment/Coefficients), [priors](Minimax/MatchingExperiment/Priors) and [upper bound](Minimax/UpperBound) |
| [Theorem 5.1](../docs/proofs/ConsistentRegretMinimization.md) | [Consistent regret minimization](ConsistentRegretMinimization.lean) | [Regret](Regret), [grid](Regret/Grid), [selector](Regret/Selector), [oracle bank](Regret/OracleBank), [screen comparison](Regret/SelectionComparison), [feasible transfer](Regret/FeasibleTransfer) and [calibration](Regret/Calibration) |
| [Theorem 5.2](../docs/proofs/EndpointEstimationConsistency.md) | [Endpoint estimation consistency](EndpointEstimationConsistency.lean) | [Empirical distribution, quartiles and pilot](Endpoint) |

## Common inputs

[Model](Model) contains the experiment, estimator, target and assumptions. [Shared](Shared) contains the [Gaussian representations](Shared/GaussianRepresentation), [covariance bounds](Shared/Covariance), [projection estimates](Shared/Projection), [screening laws](Shared/Screening) and [pair sums](Shared/PairSums). Proofs can also use individual steps of earlier results.

## Finding a covariance calculation

The two longer arguments both classify terms by their indices. Start with the quantity being bounded.

- **Lemma 4.3** bounds the conditional variance of the estimator. The [repeated indices](Variance/ConditionalVariance/RepeatedIndices) include [diagonal terms](Variance/ConditionalVariance/RepeatedIndices/Diagonal) and [three-row terms](Variance/ConditionalVariance/RepeatedIndices/ThreeRows). For distinct indices see [supported pairs](Variance/ConditionalVariance/SupportedPairs) and [null pairs](Variance/ConditionalVariance/NullPairs). The [clipping estimates](Variance/ConditionalVariance/Clipping) control the truncation error.
- **Theorem 5.1** compares feasible and oracle scores. Start with [repeated indices](Regret/FeasibleTransfer/RepeatedIndices), [three rows](Regret/FeasibleTransfer/ThreeRows) and the [Fourier argument](Regret/FeasibleTransfer/ThreeRows/Fourier). For [four rows](Regret/FeasibleTransfer/FourRows), the steps are [sign symmetry](Regret/FeasibleTransfer/FourRows/Signs), [marginal changes](Regret/FeasibleTransfer/FourRows/Margins), [rectangle bounds](Regret/FeasibleTransfer/FourRows/Rectangles), [sums over positions](Regret/FeasibleTransfer/FourRows/Sums) and [clipping](Regret/FeasibleTransfer/FourRows/Clipping).
