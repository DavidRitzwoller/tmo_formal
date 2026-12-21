# Lean sources

[Model](Model) · [Shared arguments](Shared) · [Proof dependencies](../docs/DEPENDENCIES.md)

| Result and proof guide | Lean file | Supporting arguments |
|---|---|---|
| [Lemma 4.1](../docs/proofs/Reparametrization.md) | [Reparametrization](Reparametrization.lean) | [Continuity](Reparametrization), [projection stability](Reparametrization/ProjectionStability) and [moderate deviations](Reparametrization/ModerateDeviations) |
| [Lemma 4.2](../docs/proofs/BiasApproximation.md) | [Bias approximation](BiasApproximation.lean) | [Bias](Bias), [decomposition](Bias/Decomposition), [oracle comparison](Bias/Oracle), [rare pairs](Bias/RarePairs) and [residualization](Bias/Residualization) |
| [Lemma 4.3](../docs/proofs/StandardDeviationBound.md) | [Standard deviation bound](StandardDeviationBound.lean) | [Variance reduction](Variance), [population oracle](Variance/PopulationOracle), [conditional mean](Variance/ConditionalMean) and [conditional variance](Variance/ConditionalVariance) |
| [Theorem 4.1](../docs/proofs/RiskApproximation.md) | [Risk approximation](RiskApproximation.lean) | Combines Lemmas 4.2 and 4.3 directly |
| [Theorem 4.2](../docs/proofs/MinimaxOptimality.md) | [Minimax optimality](MinimaxOptimality.lean) | [Minimax risk](Minimax), [lower bound](Minimax/LowerBound), [matching experiment](Minimax/MatchingExperiment), [coefficients](Minimax/MatchingExperiment/Coefficients), [priors](Minimax/MatchingExperiment/Priors) and [upper bound](Minimax/UpperBound) |
| [Theorem 5.1](../docs/proofs/ConsistentRegretMinimization.md) | [Consistent regret minimization](ConsistentRegretMinimization.lean) | [Regret](Regret), [grid](Regret/Grid), [selector](Regret/Selector), [oracle bank](Regret/OracleBank), [screen comparison](Regret/SelectionComparison), [feasible transfer](Regret/FeasibleTransfer) and [calibration](Regret/Calibration) |
| [Theorem 5.2](../docs/proofs/EndpointEstimationConsistency.md) | [Endpoint estimation consistency](EndpointEstimationConsistency.lean) | [Empirical distribution, quartiles and pilot](Endpoint) |

## Covariance bounds by index pattern

| Case | [Lemma 4.3](Variance/ConditionalVariance) | [Theorem 5.1](Regret/FeasibleTransfer) |
|---|---|---|
| Diagonal, equal or reversed pairs | [Repeated indices](Variance/ConditionalVariance/RepeatedIndices) · [Diagonal terms](Variance/ConditionalVariance/RepeatedIndices/Diagonal) | [Repeated indices](Regret/FeasibleTransfer/RepeatedIndices) |
| Three distinct rows | [Three-row terms](Variance/ConditionalVariance/RepeatedIndices/ThreeRows) | [Three-row terms](Regret/FeasibleTransfer/ThreeRows) · [Fourier inversion](Regret/FeasibleTransfer/ThreeRows/Fourier) |
| Four distinct rows | [Supported pairs](Variance/ConditionalVariance/SupportedPairs) · [Null pairs](Variance/ConditionalVariance/NullPairs) | [Four-row terms](Regret/FeasibleTransfer/FourRows) · [Sign symmetry](Regret/FeasibleTransfer/FourRows/Signs) · [Margins](Regret/FeasibleTransfer/FourRows/Margins) · [Rectangles](Regret/FeasibleTransfer/FourRows/Rectangles) · [Sums](Regret/FeasibleTransfer/FourRows/Sums) |
| Clipping | [Conditional variance](Variance/ConditionalVariance/Clipping) | [Feasible scores](Regret/FeasibleTransfer/FourRows/Clipping) |
