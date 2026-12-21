# Thresholding Multiple Outcomes (TMO)

This repository contains Lean 4 proofs of the three lemmas and four theorems in Sections 4 and 5 of [*Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*](https://arxiv.org/abs/2504.13295) by Stefano DellaVigna, Guido Imbens, Woojin Kim, and David M. Ritzwoller.

The paper studies how to estimate standard errors when observations are correlated across locations. The proofs cover the simplified estimator in Section 4, where the goal is to estimate the variance of a sample mean. TMO uses other outcomes observed at the same locations to decide which pairs contribute to the variance estimate.

## Proofs

To follow a result from the paper, find its number below. The first link opens the statement and proof in Lean. The proof guide explains the assumptions and walks through the argument.

| Lean proof | Proof guide | Status |
|---|---|---|
| [Lemma 4.1](TMO/Reparametrization.lean#L38) | [Reparametrization](docs/proofs/Reparametrization.md) | Proved |
| [Lemma 4.2](TMO/BiasApproximation.lean#L42) | [Bias Approximation](docs/proofs/BiasApproximation.md) | Proved |
| [Lemma 4.3](TMO/StandardDeviationBound.lean#L70) | [Standard Deviation Bound](docs/proofs/StandardDeviationBound.md) | Proved |
| [Theorem 4.1](TMO/RiskApproximation.lean#L37) | [Risk Approximation](docs/proofs/RiskApproximation.md) | Proved |
| [Theorem 4.2](TMO/MinimaxOptimality.lean#L72) | [Minimax Optimality](docs/proofs/MinimaxOptimality.md) | Proved |
| [Theorem 5.1](TMO/ConsistentRegretMinimization.lean#L34) | [Consistent Regret Minimization](docs/proofs/ConsistentRegretMinimization.md) | Proved |
| [Theorem 5.2](TMO/EndpointEstimationConsistency.lean#L63) | [Endpoint Estimation Consistency](docs/proofs/EndpointEstimationConsistency.md) | Proved |

The [model guide](docs/MODEL.md) explains the data, the estimator, and the notation. For a worked example, see how the [independent Gaussian model](examples/Independent.lean) satisfies the assumptions as the number of locations and the number of outcomes grow.

[Results](docs/RESULTS.md) · [Source guide](TMO/README.md) · [Proof dependencies](docs/DEPENDENCIES.md) · [Verification](docs/VERIFICATION.md) · [Registry](registry/results.json)
