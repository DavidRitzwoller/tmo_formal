# Thresholding Multiple Outcomes (TMO)

This repository contains Lean 4 proofs of the three lemmas and four theorems in Sections 4 and 5 of [*Using Multiple Outcomes to Adjust Standard Errors for Spatial Correlation*](https://arxiv.org/abs/2504.13295) by Stefano DellaVigna, Guido Imbens, Woojin Kim, and David M. Ritzwoller.

The proofs build on [Mathlib](https://github.com/leanprover-community/mathlib4), Lean’s general-purpose mathematics library, and [Econometrics Lean Utilities (ELU)](https://github.com/DavidRitzwoller/EconometricsLeanUtilities), a Lean 4 library that collects formal proofs of general results in probability, statistics, and econometrics for reuse across research projects. The proof guides below link to the relevant results in ELU.

| Lean proof | Proof guide |
|---|---|
| [Lemma 4.1](TMO/Reparametrization.lean#L38) | [Reparametrization](docs/proofs/Reparametrization.md) |
| [Lemma 4.2](TMO/BiasApproximation.lean#L42) | [Bias Approximation](docs/proofs/BiasApproximation.md) |
| [Lemma 4.3](TMO/StandardDeviationBound.lean#L70) | [Standard Deviation Bound](docs/proofs/StandardDeviationBound.md) |
| [Theorem 4.1](TMO/RiskApproximation.lean#L37) | [Risk Approximation](docs/proofs/RiskApproximation.md) |
| [Theorem 4.2](TMO/MinimaxOptimality.lean#L72) | [Minimax Optimality](docs/proofs/MinimaxOptimality.md) |
| [Theorem 5.1](TMO/ConsistentRegretMinimization.lean#L34) | [Consistent Regret Minimization](docs/proofs/ConsistentRegretMinimization.md) |
| [Theorem 5.2](TMO/EndpointEstimationConsistency.lean#L63) | [Endpoint Estimation Consistency](docs/proofs/EndpointEstimationConsistency.md) |

[Model](docs/MODEL.md) · [Results](docs/RESULTS.md) · [Source guide](TMO/README.md) · [Proof dependencies](docs/DEPENDENCIES.md) · [Verification](docs/VERIFICATION.md) · [Registry](registry/results.json)

[Citation](CITATION.cff) · [Apache 2.0 license for the code and documentation](LICENSE)
