# TMO

Lean formalization of the main results of *Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*.

## Proofs

| Lean proof | Proof guide | Status |
|---|---|---|
| [Lemma 4.1](TMO/Reparametrization.lean#L38) | [Reparametrization](docs/proofs/Reparametrization.md) | Proved |
| [Lemma 4.2](TMO/BiasApproximation.lean#L42) | [Bias Approximation](docs/proofs/BiasApproximation.md) | Proved |
| [Lemma 4.3](TMO/StandardDeviationBound.lean#L70) | [Standard Deviation Bound](docs/proofs/StandardDeviationBound.md) | Proved |
| [Theorem 4.1](TMO/RiskApproximation.lean#L37) | [Risk Approximation](docs/proofs/RiskApproximation.md) | Proved |
| [Theorem 4.2](TMO/MinimaxOptimality.lean#L72) | [Minimax Optimality](docs/proofs/MinimaxOptimality.md) | Proved |
| [Theorem 5.1](TMO/ConsistentRegretMinimization.lean#L34) | [Consistent Regret Minimization](docs/proofs/ConsistentRegretMinimization.md) | Proved |
| [Theorem 5.2](TMO/EndpointEstimationConsistency.lean#L63) | [Endpoint Estimation Consistency](docs/proofs/EndpointEstimationConsistency.md) | Proved |

[Model](docs/MODEL.md) · [Results](docs/RESULTS.md) · [Source guide](TMO/README.md) · [Dependencies](docs/DEPENDENCIES.md) · [Verification](docs/VERIFICATION.md) · [Registry](registry/results.json) · [Import changes](docs/MIGRATION.md)

The seven main files in [TMO](TMO) preserve the public theorem names. Start with one of the proof guides for assumptions and intermediate arguments. The [shared modules](TMO/Shared) contain the Gaussian representations, projections and covariance bounds used across the paper. The [independent Gaussian example](examples/Independent.lean) illustrates the joint limits with concrete arrays.
